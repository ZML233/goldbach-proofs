import Conjectures.Goldbach.ZwsAllSpectral.PartC13
import Conjectures.Goldbach.ZwsAllSpectral.PartC12
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartB17
import Conjectures.Goldbach.ZwsAllSpectral.PartC02
import Conjectures.Goldbach.ZwsAllSpectral.PartC01
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.PartC03
import Conjectures.Goldbach.ZwsAllSpectral.PartC10
import Conjectures.Goldbach.ZwsAllSpectral.PartB03b
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39
import Conjectures.Goldbach.ZwsAllSpectral.Reflect04

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatPost37 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective37 (N : ℕ) (he : Even N) (hl : 36 ≤ log N) (hu : log N ≤ 37) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2336 with h0|h0
  · exact Case37a.full he (by linarith only [hl]) h0
  exact Case37b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective37top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 37) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 36 with h|h
  · exact effective36top N he hl h
  exact effective37 N he h hu
end ChenLoghat
end

/- LoghatPost38 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective38 (N : ℕ) (he : Even N) (hl : 37 ≤ log N) (hu : log N ≤ 38) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2400 with h0|h0
  · exact Case38a.full he (by linarith only [hl]) h0
  exact Case38b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective38top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 38) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 37 with h|h
  · exact effective37top N he hl h
  exact effective38 N he h hu
end ChenLoghat
end

/- LoghatPost39 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective39 (N : ℕ) (he : Even N) (hl : 38 ≤ log N) (hu : log N ≤ 39) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2440 with h0|h0
  · exact Case39a.full he (by linarith only [hl]) h0
  rcases le_total (64*log N) 2450 with h1|h1
  · exact Case39b.full he (by linarith only [h0]) h1
  rcases le_total (64*log N) 2462 with h2|h2
  · exact Case39c.full he (by linarith only [h1]) h2
  rcases le_total (64*log N) 2478 with h3|h3
  · exact Case39d.full he (by linarith only [h2]) h3
  exact Case39e.full he (by linarith only [h3]) (by linarith only [hu])
theorem effective39top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 39) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 38 with h|h
  · exact effective38top N he hl h
  exact effective39 N he h hu
end ChenLoghat
end

/- Wide41Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet41a : Sheet :=
  ⟨58,856,859,38,97,2561,2592,41,lo41,hi41,
    0x3899700038726000384b50003824400037fd300037d6300037af40003788500037616000373a70003713900036ecc00036c5e000369f20003678500036519000362ad0003604200035dd700035b6d000359030003569900035430000351c700034f5f00034cf700034a8f00034828000345c10003435b000340f500033e8f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified41a : sheet41a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet41b : Sheet :=
  ⟨58,856,875,38,107,2593,2624,41,lo41,hi41,
    0x37ac900037861000375fa000373930003712d00036ec700036c61000369fc0003679700036532000362ce0003606b00035e0700035ba400035942000356e00003547e0003521d00034fbc00034d5b00034afb0003489b0003463c000343dd0003417e00033f2000033cc300033a6500033809000335ac00033350000330f4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified41b : sheet41b.Certified := by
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

/- LoghatBoundsPanel41b -/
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
namespace Case41b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet41b
  r := ⟨856,643708,1262240000,195619000,285170000,871930000,
    #[1040435975853, 1395928501203, 1513410510546, 1664145464772, 1864103497742, 2014741010168, 2132246151634, 2480854005680],
    #[1129452676848, 2058156243903, 2400040068694, 2873160522333, 3654281577599, 4234275007367, 4724257430444, 6406246175753]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 81724
  error := 1705464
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
  · exact (by decide : 2241 ≤ 2593)
  · exact (by decide : 700 ≤ 875)
  · exact (by decide : 0 < 38)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet41b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,15,0x3a4887718b48d681fc903b9782dfc6dca2613a503d2a7ba3a63e2d90bab03fbd7428fa733d00719043ae6cd2801927d046104a4c65a7b0720bc029b04ff75dc6640168601b505d87574be59f89000f7059de4e8dd3ab49000dd072e343ffbb78af3006108c2d41518f953f0003b0a0d739c6904972600250b8ed31f8aac807900170e0692ad8f2bc1dd000d1b820000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified41b,⟨_,checked41⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 913/64 := by rw [hy]; norm_num [Band.y,panel,sheet41b]
    have h₂ : c.h = 38/64 := by rw [hh]; norm_num [Band.h,panel,sheet41b]
    have h₃ : c.hi ≤ 24.009875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet41b])
    have h₄ := c.wide_T5_41b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short41_mass N
    norm_num [panel,sheet41b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short41_spacing N
  norm_num [panel,sheet41b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case41b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel41a -/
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
namespace Case41a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet41a
  r := ⟨856,643708,1262240000,195619000,289380000,882010000,
    #[1053035564640, 1413790711520, 1533002176720, 1685954887857, 1888874389833, 2041729263052, 2160966196338, 2514720769926],
    #[1157214882469, 2111557031636, 2462934489573, 2949260930481, 3752523432664, 4348904097647, 4852789645327, 6582856284326]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 83526
  error := 1322638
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
  · exact (by decide : 2241 ≤ 2561)
  · exact (by decide : 700 ≤ 859)
  · exact (by decide : 0 < 38)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet41a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨3,22,0x3a0a83e3ca0673321b903c0e82dfc6dca26170503ca87e04d7e35e5104b03d99790212caed20bb103f09742156dccc2087d041956f6f858284f06010444d6a95ff4274704610485d65a7b0720bc031904c4a60e327b650c024d050f45c0edfcf03c01b505935574be59f890012b05de7502c2e9628b00dd000000000000000000000000000000000000000007faf429236c34cb004f08bb73e6f4b54b24003b09d7d39c6904972600290af23348bca4d592001d0b49b2da0af382fe00170ca4e2ad8f2bc1dd00110d775255339aabf5000d1c433000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified41a,⟨_,checked41⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 897/64 := by rw [hy]; norm_num [Band.y,panel,sheet41a]
    have h₂ : c.h = 38/64 := by rw [hh]; norm_num [Band.h,panel,sheet41a]
    have h₃ : c.hi ≤ 23.759875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet41a])
    have h₄ := c.wide_T5_41a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short41_mass N
    norm_num [panel,sheet41a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short41_spacing N
  norm_num [panel,sheet41a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case41a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose41b -/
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
namespace Case41b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,6882511,25371773965⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 40 ≤ log N ∧ log N ≤ 41 :=
  x.logs (by change (40:ℝ)*64+1 ≤ 2593; norm_num)
    (by change (2624:ℝ) ≤ 41*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (73929926035/100000000000 + rho N * (137486420299444845/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 913/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet41b]
  have ht : x.pane.h = 38/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet41b]
  have h₃ := ChenLoghat.Rough.price1021_41 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box41b.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares41b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2624:ℝ)/64 - _ - 2*((875:ℝ)/64) ≤ 856/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=682202/1000000) (δ:=6920/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (6882511:ℝ)
    norm_num
  · change (25371773965:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2624 := x.ceiling
    linarith only [x.hi,h]
  have h : (2593:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2593:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2624) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case41b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose41a -/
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
namespace Case41a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,5443025,26153549635⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 40 ≤ log N ∧ log N ≤ 41 :=
  x.logs (by change (40:ℝ)*64+1 ≤ 2561; norm_num)
    (by change (2592:ℝ) ≤ 41*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (73139650365/100000000000 + rho N * (108696711590759454/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 897/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet41a]
  have ht : x.pane.h = 38/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet41a]
  have h₃ := ChenLoghat.Rough.price1021_41 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box41a.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares41a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2592:ℝ)/64 - _ - 2*((859:ℝ)/64) ≤ 856/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=682026/1000000) (δ:=7005/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (5443025:ℝ)
    norm_num
  · change (26153549635:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2592 := x.ceiling
    linarith only [x.hi,h]
  have h : (2561:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2561:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2592) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case41a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose40c -/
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
namespace Case40c
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,4666933,25905019285⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 39 ≤ log N ∧ log N ≤ 40 :=
  x.logs (by change (39:ℝ)*64+1 ≤ 2539; norm_num)
    (by change (2560:ℝ) ≤ 40*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (73382380715/100000000000 + rho N * (93174866974896711/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 893/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet40c]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet40c]
  have h₃ := ChenLoghat.Rough.price1021_40 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box40c.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares40c h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2560:ℝ)/64 - _ - 2*((853:ℝ)/64) ≤ 836/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681847/1000000) (δ:=7063/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (4666933:ℝ)
    norm_num
  · change (25905019285:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2560 := x.ceiling
    linarith only [x.hi,h]
  have h : (2539:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2539:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2560) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case40c
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose40b -/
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
namespace Case40b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,3968559,26440357785⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 39 ≤ log N ∧ log N ≤ 40 :=
  x.logs (by change (39:ℝ)*64+1 ≤ 2517; norm_num)
    (by change (2538:ℝ) ≤ 40*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (72840942215/100000000000 + rho N * (79207390957875222/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 882/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet40b]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet40b]
  have h₃ := ChenLoghat.Rough.price1021_40 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box40b.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares40b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2538:ℝ)/64 - _ - 2*((842:ℝ)/64) ≤ 836/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681721/1000000) (δ:=7124/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (3968559:ℝ)
    norm_num
  · change (26440357785:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2538 := x.ceiling
    linarith only [x.hi,h]
  have h : (2517:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2517:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2538) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case40b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose40a -/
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
namespace Case40a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,3401034,27032285160⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 39 ≤ log N ∧ log N ≤ 40 :=
  x.logs (by change (39:ℝ)*64+1 ≤ 2497; norm_num)
    (by change (2516:ℝ) ≤ 40*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (72243414840/100000000000 + rho N * (67856897593828599/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 871/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet40a]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet40a]
  have h₃ := ChenLoghat.Rough.price1021_40 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box40a.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares40a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2516:ℝ)/64 - _ - 2*((831:ℝ)/64) ≤ 836/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681592/1000000) (δ:=7180/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (3401034:ℝ)
    norm_num
  · change (27032285160:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2516 := x.ceiling
    linarith only [x.hi,h]
  have h : (2497:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2497:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2516) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case40a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost40 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective40 (N : ℕ) (he : Even N) (hl : 39 ≤ log N) (hu : log N ≤ 40) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2516 with h0|h0
  · exact Case40a.full he (by linarith only [hl]) h0
  rcases le_total (64*log N) 2538 with h1|h1
  · exact Case40b.full he (by linarith only [h0]) h1
  exact Case40c.full he (by linarith only [h1]) (by linarith only [hu])
theorem effective40top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 40) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 39 with h|h
  · exact effective39top N he hl h
  exact effective40 N he h hu
end ChenLoghat
end

/- LoghatPost41 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective41 (N : ℕ) (he : Even N) (hl : 40 ≤ log N) (hu : log N ≤ 41) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2592 with h0|h0
  · exact Case41a.full he (by linarith only [hl]) h0
  exact Case41b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective41top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 41) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 40 with h|h
  · exact effective40top N he hl h
  exact effective41 N he h hu
end ChenLoghat
end

/- Wide42Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet42a : Sheet :=
  ⟨58,876,881,36,113,2625,2656,42,lo42,hi42,
    0x3abc20003a9550003a6e80003a47c0003a21000039fa400039d3900039ace00039864000395fa000393900003912700038ebe00038c55000389ed000387850003851e000382b70003805000037de900037b830003791e000376b900037454000371ef00036f8b00036d2700036ac400036861000365ff0003639c0003613b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified42a : sheet42a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet42b : Sheet :=
  ⟨58,876,897,36,131,2657,2688,42,lo42,hi42,
    0x39c9f00039a3c000397d90003957600039314000390b200038e5100038bef0003898f0003872e000384ce0003826e0003800f00037db000037b51000378f30003769500037438000371db00036f7e00036d2200036ac60003686a0003660f000363b40003615900035eff00035ca500035a4c000357f30003559b00035342⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified42b : sheet42b.Certified := by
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

/- LoghatBoundsPanel42b -/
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
namespace Case42b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet42b
  r := ⟨876,879845,1285378000,190641000,285740000,871600000,
    #[1040466461486, 1396680266729, 1514393431820, 1665424066548, 1865788800782, 2016722571711, 2134460393928, 2483765181752],
    #[1129695891225, 2060660866526, 2403417710500, 2877796214838, 3661242341066, 4242923242644, 4734374555666, 6421663568625]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 79794
  error := 2502724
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
  · exact (by decide : 2241 ≤ 2657)
  · exact (by decide : 700 ≤ 897)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet42b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,16,0x3c4f8d6fbb7283e34b503dfb8a1a60f6a991fc903ec182dfc6dca2613a5041367ba3a63e2d90bab044d37428fa733d0071904a016cd2801927d04610524965a7b0720bc029b059635dc6640168601b5069a9574be59f89000f7065ae4e8dd3ab49000dd0877146f1a08e8c300610a0e841518f953f0003b0b91e39c6904972600250d53d31f8aac80790017103252ad8f2bc1dd000d1fd0a000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified42b,⟨_,checked42⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 933/64 := by rw [hy]; norm_num [Band.y,panel,sheet42b]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet42b]
    have h₃ : c.hi ≤ 24.634875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet42b])
    have h₄ := c.wide_T5_42b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short42_mass N
    norm_num [panel,sheet42b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short42_spacing N
  norm_num [panel,sheet42b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case42b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel42a -/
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
namespace Case42a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet42a
  r := ⟨876,879845,1285378000,190641000,290930000,883460000,
    #[1055439261258, 1418143663610, 1537987819051, 1691750871995, 1895768384247, 2049434311832, 2169306434391, 2524956010558],
    #[1162789037410, 2125041902460, 2479397375627, 2969926014070, 3780528786847, 4382296593313, 4890803491975, 6637152686282]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 80665
  error := 2239364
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
  · exact (by decide : 2241 ≤ 2625)
  · exact (by decide : 700 ≤ 881)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet42a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,15,0x3faa890fb6cdedf1fc9040f582dfc6dca2613a50437f7ba3a63e2d90bab0473b7428fa733d0071904c976cd2801927d04610552765a7b0720bc029b05c7f5dc6640168601b506d54574be59f89000f7069344e8dd3ab49000dd0890144cafb5c74800610a67441518f953f0003b0bf7c39c6904972600250dc8c31f8aac8079001710c002ad8f2bc1dd000d20e06000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified42a,⟨_,checked42⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 917/64 := by rw [hy]; norm_num [Band.y,panel,sheet42a]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet42a]
    have h₃ : c.hi ≤ 24.384875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet42a])
    have h₄ := c.wide_T5_42a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short42_mass N
    norm_num [panel,sheet42a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short42_spacing N
  norm_num [panel,sheet42a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case42a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose42b -/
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
namespace Case42b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,10387129,24942268705⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 41 ≤ log N ∧ log N ≤ 42 :=
  x.logs (by change (41:ℝ)*64+1 ≤ 2657; norm_num)
    (by change (2688:ℝ) ≤ 42*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (74375731295/100000000000 + rho N * (207578799816033974/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 933/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet42b]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet42b]
  have h₃ := ChenLoghat.Rough.price1021_42 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box42b.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares42b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2688:ℝ)/64 - _ - 2*((897:ℝ)/64) ≤ 876/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=682540/1000000) (δ:=6757/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (10387129:ℝ)
    norm_num
  · change (24942268705:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2688 := x.ceiling
    linarith only [x.hi,h]
  have h : (2657:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2657:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2688) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case42b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose42a -/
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
namespace Case42a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,8198332,25707639695⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 41 ≤ log N ∧ log N ≤ 42 :=
  x.logs (by change (41:ℝ)*64+1 ≤ 2625; norm_num)
    (by change (2656:ℝ) ≤ 42*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (73602360305/100000000000 + rho N * (163802851161797621/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 917/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet42a]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet42a]
  have h₃ := ChenLoghat.Rough.price1021_42 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box42a.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares42a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2656:ℝ)/64 - _ - 2*((881:ℝ)/64) ≤ 876/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=682373/1000000) (δ:=6837/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (8198332:ℝ)
    norm_num
  · change (25707639695:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2656 := x.ceiling
    linarith only [x.hi,h]
  have h : (2625:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2625:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2656) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case42a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost42 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective42 (N : ℕ) (he : Even N) (hl : 41 ≤ log N) (hu : log N ≤ 42) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2656 with h0|h0
  · exact Case42a.full he (by linarith only [hl]) h0
  exact Case42b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective42top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 42) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 41 with h|h
  · exact effective41top N he hl h
  exact effective42 N he h hu
end ChenLoghat
end

/- Wide43Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet43a : Sheet :=
  ⟨61,900,901,36,139,2689,2720,43,lo43,hi43,
    0x39c04000399ac00039754000394fd000392a60003904f00038df900038ba30003894e000386f8000384a30003824f00037ffb00037da700037b5300037900000376ae0003745b0003720900036fb800036d6600036b15000368c50003667500036425000361d500035f8600035d3700035ae90003589b0003564d00035400⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified43a : sheet43a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet43b : Sheet :=
  ⟨61,900,917,36,157,2721,2752,43,lo43,hi43,
    0x38d7000038b21000388d20003868400038436000381e900037f9c00037d4f00037b02000378b60003766b0003741f000371d400036f8a00036d3f00036af5000368ac0003666200036419000361d100035f8900035d4100035af9000358b20003566b00035425000351df00034f9900034d5400034b0f000348cb00034686⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified43b : sheet43b.Certified := by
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

/- LoghatBoundsPanel43b -/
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
namespace Case43b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet43b
  r := ⟨900,1280166,1264741000,184321000,284300000,869430000,
    #[1037420071222, 1391827228236, 1508951104655, 1659226627282, 1858574083821, 2008752402499, 2125899226692, 2473443533184],
    #[1122900672568, 2046058084452, 2385897088854, 2856183955681, 3632607702235, 4209116306184, 4696151396600, 6368002854998]⟩
  inside := [43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]
  top := 46
  first := 47
  coeff := 81952
  error := 4273992
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (46:ℝ)-1 ≤ z61
    norm_num
    exact z61_range.1
  change exp (61/16) < (46:ℝ)
  exact z61_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2721)
  · exact (by decide : 700 ≤ 917)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet43b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,10,0x3cbd929702dc10d57e304364916288fba9a1fc90498382ee8e099a20ba7056a97428fa733d0046106c9a65a7b0720bc01b5097ad574be59f89000950c8d847ce732324c003b1111539c690497260017130082ad8f2bc1dd000d256aa000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified43b,⟨_,checked43⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 953/64 := by rw [hy]; norm_num [Band.y,panel,sheet43b]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet43b]
    have h₃ : c.hi ≤ 25.134875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet43b])
    have h₄ := c.wide_T5_43b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short43_mass N
    norm_num [panel,sheet43b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short43_spacing N
  norm_num [panel,sheet43b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case43b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel43a -/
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
namespace Case43a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet43a
  r := ⟨900,1280166,1264741000,184321000,288290000,877490000,
    #[1047885107906, 1407287606359, 1526047909775, 1678421242681, 1880580477266, 2032856791352, 2151643328192, 2504065496769],
    #[1146026032376, 2092344089641, 2440790865222, 2923090235427, 3719846082636, 4311373185623, 4811183206255, 6527407288687]⟩
  inside := [43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]
  top := 46
  first := 47
  coeff := 83015
  error := 3651005
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (46:ℝ)-1 ≤ z61
    norm_num
    exact z61_range.1
  change exp (61/16) < (46:ℝ)
  exact z61_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2689)
  · exact (by decide : 700 ≤ 901)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet43a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,9,0x44348f66e8aa6d61fc904b7282ee8e099a20bab058f57428fa733d0046106f7765a7b0720bc01b508261574be59f89000dd0ce1447ce732324c003b1182739c690497260017137d72ad8f2bc1dd000d26586000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified43a,⟨_,checked43⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 937/64 := by rw [hy]; norm_num [Band.y,panel,sheet43a]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet43a]
    have h₃ : c.hi ≤ 24.884875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet43a])
    have h₄ := c.wide_T5_43a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short43_mass N
    norm_num [panel,sheet43a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short43_spacing N
  norm_num [panel,sheet43a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case43a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose43b -/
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
namespace Case43b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,17305461,25299733180⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 42 ≤ log N ∧ log N ≤ 43 :=
  x.logs (by change (42:ℝ)*64+1 ≤ 2721; norm_num)
    (by change (2752:ℝ) ≤ 43*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z61 (ramp x.pane) + B .first N z61 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z61 * (74000366820/100000000000 + rho N * (345509120333701589/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 953/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet43b]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet43b]
  have h₃ := ChenLoghat.Rough.price1021_43 (z:=z61) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z61_range.2
  have hz := below61 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box43b.full Allowance.good61 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z61_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good61 hz h₁ Allowance.squares43b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z61 (ramp x.pane) ≤ B .first N z61 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2752:ℝ)/64 - _ - 2*((917:ℝ)/64) ≤ 900/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross61 he (by linarith only [hl.1])
  refine x.combined (κ:=682862/1000000) (δ:=6935/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density61 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (17305461:ℝ)
    norm_num
  · change (25299733180:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2752 := x.ceiling
    linarith only [x.hi,h]
  have h : (2721:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2721:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2752) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case43b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose43a -/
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
namespace Case43a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,13664479,26029354475⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 42 ≤ log N ∧ log N ≤ 43 :=
  x.logs (by change (42:ℝ)*64+1 ≤ 2689; norm_num)
    (by change (2720:ℝ) ≤ 43*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z61 (ramp x.pane) + B .first N z61 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z61 * (73262645525/100000000000 + rho N * (272689489757656402/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 937/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet43a]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet43a]
  have h₃ := ChenLoghat.Rough.price1021_43 (z:=z61) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z61_range.2
  have hz := below61 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box43a.full Allowance.good61 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z61_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good61 hz h₁ Allowance.squares43a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z61 (ramp x.pane) ≤ B .first N z61 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2720:ℝ)/64 - _ - 2*((901:ℝ)/64) ≤ 900/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross61 he (by linarith only [hl.1])
  refine x.combined (κ:=682703/1000000) (δ:=7016/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density61 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (13664479:ℝ)
    norm_num
  · change (26029354475:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2720 := x.ceiling
    linarith only [x.hi,h]
  have h : (2689:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2689:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2720) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case43a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost43 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective43 (N : ℕ) (he : Even N) (hl : 42 ≤ log N) (hu : log N ≤ 43) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2720 with h0|h0
  · exact Case43a.full he (by linarith only [hl]) h0
  exact Case43b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective43top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 43) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 42 with h|h
  · exact effective42top N he hl h
  exact effective43 N he h hu
end ChenLoghat
end

/- Wide44Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet44a : Sheet :=
  ⟨61,912,927,36,173,2753,2784,44,lo44,hi44,
    0x3a08500039e3700039bea0003999d0003975000039504000392b80003906d00038e2100038bd70003898c00038742000384f8000382ae0003806500037e1c00037bd40003798c00037744000374fc000372b50003706e00036e2800036be20003699c0003675700036512000362cd0003608900035e4500035c01000359be⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified44a : sheet44a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet44b : Sheet :=
  ⟨61,912,943,36,193,2785,2816,44,lo44,hi44,
    0x3924a0003900600038dc100038b7d00038939000386f6000384b2000382700003802d00037deb00037ba90003796700037726000374e5000372a50003706500036e2500036be5000369a60003676700036529000362eb000360ad00035e7000035c33000359f6000357ba0003557e000353420003510700034ecc00034c91⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified44b : sheet44b.Certified := by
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

/- LoghatBoundsPanel44b -/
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
namespace Case44b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet44b
  r := ⟨912,1544175,1277976000,181565000,281500000,863760000,
    #[1030062706343, 1380964450085, 1496939890158, 1645743177194, 1843117523803, 1991823496898, 2107819613687, 2451940844351],
    #[1106785914929, 2013849179962, 2347707831279, 2809650178355, 3571956430341, 4138036098075, 4616201267106, 6257250226921]⟩
  inside := [43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]
  top := 46
  first := 47
  coeff := 80005
  error := 5770323
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (46:ℝ)-1 ≤ z61
    norm_num
    exact z61_range.1
  change exp (61/16) < (46:ℝ)
  exact z61_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2785)
  · exact (by decide : 700 ≤ 943)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet44b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,18,0x3d46990382a14968fff03f3b983b2d762a9573b03f8c917bb6d0315347f040af8a2aac689681fc3042f182ee8e099a21399047547ba3a63e2d90ba704d36743835a2dff07190552d6d21ad4b1c30461060a165a7b0720bc029b06aa35dc6640168601b50803c574be59f89000f70940a4e8dd3ab49000950a8f647ce732324c00610c82741518f953f0003b0e73039c69049726002510b0e31f8aac80790017145402ad8f2bc1dd000d28145000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified44b,⟨_,checked44⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 979/64 := by rw [hy]; norm_num [Band.y,panel,sheet44b]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet44b]
    have h₃ : c.hi ≤ 25.728625 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet44b])
    have h₄ := c.wide_T5_44b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short44_mass N
    norm_num [panel,sheet44b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short44_spacing N
  norm_num [panel,sheet44b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case44b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel44a -/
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
namespace Case44a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet44a
  r := ⟨912,1544175,1277976000,181565000,285340000,872880000,
    #[1041481526366, 1397183749768, 1514736553434, 1665562527752, 1865638306184, 2016366621007, 2133942264980, 2482757908017],
    #[1131687084769, 2061799781285, 2404193953006, 2878010313695, 3660228898941, 4241045331075, 4731714056414, 6416005248826]⟩
  inside := [43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47]
  top := 46
  first := 47
  coeff := 81038
  error := 5326095
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (46:ℝ)-1 ≤ z61
    norm_num
    exact z61_range.1
  change exp (61/16) < (46:ℝ)
  exact z61_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2753)
  · exact (by decide : 700 ≤ 927)
  · exact (by decide : 0 < 36)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet44a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,10,0x3fa99577b9e6327573b0460c917bb6d03151fc304d8582ee8e099a20ba705ccc743835a2dff04610758c65a7b0720bc01b50a57c574be59f89000950dbe847ce732324c003b12b8439c69049726001714da32ad8f2bc1dd000d29174000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified44a,⟨_,checked44⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 963/64 := by rw [hy]; norm_num [Band.y,panel,sheet44a]
    have h₂ : c.h = 36/64 := by rw [hh]; norm_num [Band.h,panel,sheet44a]
    have h₃ : c.hi ≤ 25.478625 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet44a])
    have h₄ := c.wide_T5_44a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short44_mass N
    norm_num [panel,sheet44a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short44_spacing N
  norm_num [panel,sheet44a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case44a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose44b -/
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
namespace Case44b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,26828520,24415243600⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 43 ≤ log N ∧ log N ≤ 44 :=
  x.logs (by change (43:ℝ)*64+1 ≤ 2785; norm_num)
    (by change (2816:ℝ) ≤ 44*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z61 (ramp x.pane) + B .first N z61 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z61 * (74900456400/100000000000 + rho N * (535970307614518094/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 979/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet44b]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet44b]
  have h₃ := ChenLoghat.Rough.price1021_44 (z:=z61) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z61_range.2
  have hz := below61 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box44b.full Allowance.good61 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z61_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good61 hz h₁ Allowance.squares44b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z61 (ramp x.pane) ≤ B .first N z61 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2816:ℝ)/64 - _ - 2*((943:ℝ)/64) ≤ 912/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross61 he (by linarith only [hl.1])
  refine x.combined (κ:=683170/1000000) (δ:=6779/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density61 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (26828520:ℝ)
    norm_num
  · change (24415243600:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2816 := x.ceiling
    linarith only [x.hi,h]
  have h : (2785:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2785:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2816) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case44b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose44a -/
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
namespace Case44a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,21146766,25125186725⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 43 ≤ log N ∧ log N ≤ 44 :=
  x.logs (by change (43:ℝ)*64+1 ≤ 2753; norm_num)
    (by change (2784:ℝ) ≤ 44*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z61 (ramp x.pane) + B .first N z61 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z61 * (74182813275/100000000000 + rho N * (422335228714429487/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 963/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet44a]
  have ht : x.pane.h = 36/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet44a]
  have h₃ := ChenLoghat.Rough.price1021_44 (z:=z61) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z61_range.2
  have hz := below61 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box44a.full Allowance.good61 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z61_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good61 hz h₁ Allowance.squares44a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z61 (ramp x.pane) ≤ B .first N z61 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2784:ℝ)/64 - _ - 2*((927:ℝ)/64) ≤ 912/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross61 he (by linarith only [hl.1])
  refine x.combined (κ:=683018/1000000) (δ:=6856/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density61 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (21146766:ℝ)
    norm_num
  · change (25125186725:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2784 := x.ceiling
    linarith only [x.hi,h]
  have h : (2753:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2753:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2784) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case44a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost44 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective44 (N : ℕ) (he : Even N) (hl : 43 ≤ log N) (hu : log N ≤ 44) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2784 with h0|h0
  · exact Case44a.full he (by linarith only [hl]) h0
  exact Case44b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective44top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 44) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 43 with h|h
  · exact effective43top N he hl h
  exact effective44 N he h hu
end ChenLoghat
end

/- Wide45Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet45a : Sheet :=
  ⟨64,928,951,34,199,2817,2848,45,lo45,hi45,
    0x38805000385cc000383930003815b00037f2300037ceb00037ab30003787c000376460003740f000371d900036fa300036d6e00036b3900036904000366cf0003649b000362670003603400035e0100035bce0003599b000357690003553800035306000350d500034ea400034c7400034a4400034814000345e5000343b6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified45a : sheet45a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet45b : Sheet :=
  ⟨64,928,967,34,229,2849,2880,45,lo45,hi45,
    0x37a3400037803000375d3000373a30003717300036f4300036d1400036ae6000368b7000366890003645b0003622e0003600000035dd400035ba70003597b0003574f00035523000352f8000350cd00034ea300034c7900034a4f00034825000345fc000343d3000341ab00033f8300033d5b00033b340003390c000336e6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified45b : sheet45b.Certified := by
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

/- LoghatBoundsPanel45b -/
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
namespace Case45b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet45b
  r := ⟨928,1982760,1255212000,177567000,277230000,855060000,
    #[1018790434025, 1364346727160, 1478570641154, 1625128544770, 1819494112225, 1965954577298, 2080195781715, 2419096800464],
    #[1082329439040, 1965080835434, 2289907983021, 2739251365303, 3480256269341, 4030598045615, 4495380350681, 6089968992880]⟩
  inside := [53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59]
  top := 55
  first := 59
  coeff := 82094
  error := 8802223
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (55:ℝ)-1 ≤ z64
    norm_num
    exact z64_range.1
  change exp (64/16) < (55:ℝ)
  exact z64_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2849)
  · exact (by decide : 700 ≤ 967)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet45b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,10,0x40e69e03ec9c9f156c5044979183d807fae1fc304db682ee8e099a20ba705f3d74658871ea3046107a6465a7b0720bc01b50ae32574be59f89000950e89c47ce732324c003b13d9c39c690497260017162272ad8f2bc1dd000d2bb7e000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified45b,⟨_,checked45⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1001/64 := by rw [hy]; norm_num [Band.y,panel,sheet45b]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [Band.h,panel,sheet45b]
    have h₃ : c.hi ≤ 26.134875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet45b])
    have h₄ := c.wide_T5_45b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short45_mass N
    norm_num [panel,sheet45b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short45_spacing N
  norm_num [panel,sheet45b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case45b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel45a -/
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
namespace Case45a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet45a
  r := ⟨928,1982760,1255212000,177567000,281790000,862760000,
    #[1029255485041, 1380528488083, 1496620085792, 1645571584470, 1843155656639, 1992010437015, 2108124066428, 2452599940264],
    #[1105210709784, 2012835793036, 2346937547731, 2809261029900, 3572418856553, 4139095914106, 4617804577978, 6260950371109]⟩
  inside := [53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59]
  top := 55
  first := 59
  coeff := 82907
  error := 7634549
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (55:ℝ)-1 ≤ z64
    norm_num
    exact z64_range.1
  change exp (64/16) < (55:ℝ)
  exact z64_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2817)
  · exact (by decide : 700 ≤ 951)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet45a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,10,0x410499e8c8748ec56f5046af917bb6d03151fc30501682ee8e099a20ba7061fd743835a2dff046107e1565a7b0720bc01b50b36a574be59f89000950ef8547ce732324c003b146f439c69049726001716c742ad8f2bc1dd000d2cee7000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified45a,⟨_,checked45⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 985/64 := by rw [hy]; norm_num [Band.y,panel,sheet45a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [Band.h,panel,sheet45a]
    have h₃ : c.hi ≤ 25.884875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet45a])
    have h₄ := c.wide_T5_45a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short45_mass N
    norm_num [panel,sheet45a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short45_spacing N
  norm_num [panel,sheet45a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case45a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose45b -/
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
namespace Case45b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,44642015,24344067100⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 44 ≤ log N ∧ log N ≤ 45 :=
  x.logs (by change (44:ℝ)*64+1 ≤ 2849; norm_num)
    (by change (2880:ℝ) ≤ 45*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z64 (ramp x.pane) + B .first N z64 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z64 * (74959132900/100000000000 + rho N * (890812997218568993/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1001/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet45b]
  have ht : x.pane.h = 34/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet45b]
  have h₃ := ChenLoghat.Rough.price1021_45 (z:=z64) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z64_range.2
  have hz := below64 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box45b.full Allowance.good64 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z64_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good64 hz h₁ Allowance.squares45b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z64 (ramp x.pane) ≤ B .first N z64 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2880:ℝ)/64 - _ - 2*((967:ℝ)/64) ≤ 928/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross64 he (by linarith only [hl.1])
  refine x.combined (κ:=683464/1000000) (δ:=6909/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density64 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (44642015:ℝ)
    norm_num
  · change (24344067100:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2880 := x.ceiling
    linarith only [x.hi,h]
  have h : (2849:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2849:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2880) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case45b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose45a -/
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
namespace Case45a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,35222401,25029977970⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 44 ≤ log N ∧ log N ≤ 45 :=
  x.logs (by change (44:ℝ)*64+1 ≤ 2817; norm_num)
    (by change (2848:ℝ) ≤ 45*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z64 (ramp x.pane) + B .first N z64 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z64 * (74265522030/100000000000 + rho N * (702420717046642928/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 985/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet45a]
  have ht : x.pane.h = 34/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet45a]
  have h₃ := ChenLoghat.Rough.price1021_45 (z:=z64) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z64_range.2
  have hz := below64 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box45a.full Allowance.good64 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z64_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good64 hz h₁ Allowance.squares45a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z64 (ramp x.pane) ≤ B .first N z64 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2848:ℝ)/64 - _ - 2*((951:ℝ)/64) ≤ 928/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross64 he (by linarith only [hl.1])
  refine x.combined (κ:=683319/1000000) (δ:=6986/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density64 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (35222401:ℝ)
    norm_num
  · change (25029977970:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2848 := x.ceiling
    linarith only [x.hi,h]
  have h : (2817:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2817:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2848) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case45a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost45 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective45 (N : ℕ) (he : Even N) (hl : 44 ≤ log N) (hu : log N ≤ 45) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2848 with h0|h0
  · exact Case45a.full he (by linarith only [hl]) h0
  exact Case45b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective45top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 45) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 44 with h|h
  · exact effective44top N he hl h
  exact effective45 N he h hu
end ChenLoghat
end

/- Wide46Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet46a : Sheet :=
  ⟨67,956,969,34,241,2881,2912,46,lo46,hi46,
    0x390bd00038e9000038c6300038a360003880a000385de000383b30003818700037f5c00037d3200037b07000378dd000376b30003748a000372610003703800036e1000036be8000369c000036798000365710003634a0003612300035efd00035cd700035ab20003588c00035667000354430003521e00034ffb00034dd7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified46a : sheet46a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet46b : Sheet :=
  ⟨67,956,985,34,271,2913,2944,46,lo46,hi46,
    0x3818700037f6200037d3e00037b1a000378f6000376d2000374af0003728c0003706900036e4700036c2500036a03000367e1000365c00003639f0003617f00035f5f00035d3f00035b1f00035900000356e1000354c2000352a40003508600034e6900034c4b00034a2e00034812000345f5000343d9000341bd00033fa2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified46b : sheet46b.Certified := by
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

/- LoghatBoundsPanel46b -/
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
namespace Case46b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet46b
  r := ⟨956,3070958,1251584000,171290000,277650000,854480000,
    #[1018479591680, 1364569070345, 1478962772308, 1625737704970, 1820404059218, 1967082084196, 2081494405967, 2420908998459],
    #[1081823827865, 1965973095294, 2291349959522, 2741497395992, 3484045363098, 4035498994529, 4501258242781, 6099424559070]⟩
  inside := [61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67]
  top := 66
  first := 67
  coeff := 83597
  error := 13704615
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (66:ℝ)-1 ≤ z67
    norm_num
    exact z67_range.1
  change exp (67/16) < (66:ℝ)
  exact z67_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2913)
  · exact (by decide : 700 ≤ 985)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet46b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,11,0x3fdda2efad0105ce9e90451aa007a0a210856c504a949183d807fae1fc3057de82ee8e099a20ba706f5374658871ea304610924365a7b0720bc01b50d326574be59f890009511b9647ce732324c003b1843b39c6904972600171b1332ad8f2bc1dd000d3582b000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified46b,⟨_,checked46⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1019/64 := by rw [hy]; norm_num [Band.y,panel,sheet46b]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [Band.h,panel,sheet46b]
    have h₃ : c.hi ≤ 26.666125 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet46b])
    have h₄ := c.wide_T5_46b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short46_mass N
    norm_num [panel,sheet46b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short46_spacing N
  norm_num [panel,sheet46b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case46b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel46a -/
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
namespace Case46a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet46a
  r := ⟨956,3070958,1251584000,171290000,281270000,863100000,
    #[1029266310212, 1379881112984, 1495761875307, 1644443705230, 1841656632242, 1990241210959, 2106142600933, 2449982663586],
    #[1105071306186, 2010684539234, 2344008606835, 2805210197750, 3566288661431, 4131457433224, 4608852232856, 6247251713174]⟩
  inside := [61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67]
  top := 66
  first := 67
  coeff := 84392
  error := 11764020
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (66:ℝ)-1 ≤ z67
    norm_num
    exact z67_range.1
  change exp (67/16) < (66:ℝ)
  exact z67_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2881)
  · exact (by decide : 700 ≤ 969)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet46a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨1,10,0x469a9f82191b03c56c504c779183d807fae1fc305a1582ee8e099a20ba70721f74658871ea30461095ed65a7b0720bc01b50d86c574be59f8900095122a447ce732324c003b18dd839c6904972600171bbdf2ad8f2bc1dd000d36ccf000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified46a,⟨_,checked46⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1003/64 := by rw [hy]; norm_num [Band.y,panel,sheet46a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [Band.h,panel,sheet46a]
    have h₃ : c.hi ≤ 26.416125 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet46a])
    have h₄ := c.wide_T5_46a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short46_mass N
    norm_num [panel,sheet46a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short46_spacing N
  norm_num [panel,sheet46a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case46a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose46b -/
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
namespace Case46b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,71491528,24553826195⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 45 ≤ log N ∧ log N ≤ 46 :=
  x.logs (by change (45:ℝ)*64+1 ≤ 2913; norm_num)
    (by change (2944:ℝ) ≤ 46*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z67 (ramp x.pane) + B .first N z67 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z67 * (74734073805/100000000000 + rho N * (1425670554696525712/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1019/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet46b]
  have ht : x.pane.h = 34/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet46b]
  have h₃ := ChenLoghat.Rough.price1021_46 (z:=z67) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z67_range.2
  have hz := below67 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box46b.full Allowance.good67 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z67_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good67 hz h₁ Allowance.squares46b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z67 (ramp x.pane) ≤ B .first N z67 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2944:ℝ)/64 - _ - 2*((985:ℝ)/64) ≤ 956/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross67 he (by linarith only [hl.1])
  refine x.combined (κ:=683745/1000000) (δ:=6995/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density67 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (71491528:ℝ)
    norm_num
  · change (24553826195:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2944 := x.ceiling
    linarith only [x.hi,h]
  have h : (2913:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2913:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2944) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case46b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose46a -/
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
namespace Case46a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,56228593,25234820610⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 45 ≤ log N ∧ log N ≤ 46 :=
  x.logs (by change (45:ℝ)*64+1 ≤ 2881; norm_num)
    (by change (2912:ℝ) ≤ 46*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z67 (ramp x.pane) + B .first N z67 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z67 * (74045379390/100000000000 + rho N * (1120411855793950074/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1003/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet46a]
  have ht : x.pane.h = 34/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet46a]
  have h₃ := ChenLoghat.Rough.price1021_46 (z:=z67) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z67_range.2
  have hz := below67 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box46a.full Allowance.good67 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z67_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good67 hz h₁ Allowance.squares46a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z67 (ramp x.pane) ≤ B .first N z67 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2912:ℝ)/64 - _ - 2*((969:ℝ)/64) ≤ 956/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross67 he (by linarith only [hl.1])
  refine x.combined (κ:=683606/1000000) (δ:=7072/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density67 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (56228593:ℝ)
    norm_num
  · change (25234820610:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2912 := x.ceiling
    linarith only [x.hi,h]
  have h : (2881:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2881:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2912) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case46a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost46 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective46 (N : ℕ) (he : Even N) (hl : 45 ≤ log N) (hu : log N ≤ 46) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2912 with h0|h0
  · exact Case46a.full he (by linarith only [hl]) h0
  exact Case46b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective46top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 46) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 45 with h|h
  · exact effective45top N he hl h
  exact effective46 N he h hu
end ChenLoghat
end

