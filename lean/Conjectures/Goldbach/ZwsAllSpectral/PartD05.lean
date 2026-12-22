import Conjectures.Goldbach.ZwsAllSpectral.SpanPos
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartD04
import Conjectures.Goldbach.ZwsAllSpectral.PartC07
import Conjectures.Goldbach.ZwsAllSpectral.PartC06

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Wide57Cuts84 -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc57 : Space.Arc.TailBill 84 1152 1227064 138224 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short57_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1152/64)) ≤ 1.227064 := by
  have h := (arc57.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short57_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1152/64)) ⌊exp (1152/64)⌋₊ ≤
    0.138224 * exp (1152/64) := by
  have h := (arc57.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short57_ceiling : exp (1152/64) ≤ 65659970 := by
  have h := Second.Frames.exp_lt_integer (a:=1152) (b:=64) (n:=65659970)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc58 : Space.Arc.TailBill 84 1216 1281154 129356 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short58_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1216/64)) ≤ 1.281154 := by
  have h := (arc58.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short58_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1216/64)) ⌊exp (1216/64)⌋₊ ≤
    0.129356 * exp (1216/64) := by
  have h := (arc58.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short58_ceiling : exp (1216/64) ≤ 178482301 := by
  have h := Second.Frames.exp_lt_integer (a:=1216) (b:=64) (n:=178482301)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc59 : Space.Arc.TailBill 84 1216 1281154 129356 := arc58
set_option maxRecDepth 131072 in
abbrev short59_mass := short58_mass
set_option maxRecDepth 131072 in
abbrev short59_spacing := short58_spacing
set_option maxRecDepth 131072 in
abbrev short59_ceiling := short58_ceiling
set_option maxRecDepth 131072 in
theorem arc60 : Space.Arc.TailBill 84 1216 1281154 129356 := arc58
set_option maxRecDepth 131072 in
abbrev short60_mass := short58_mass
set_option maxRecDepth 131072 in
abbrev short60_spacing := short58_spacing
set_option maxRecDepth 131072 in
abbrev short60_ceiling := short58_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc61 : Space.Arc.TailBill 84 1280 1332468 121390 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short61_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (84/16) (1280/64)) ≤ 1.332468 := by
  have h := (arc61.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short61_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (84/16) (1280/64)) ⌊exp (1280/64)⌋₊ ≤
    0.121390 * exp (1280/64) := by
  have h := (arc61.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short61_ceiling : exp (1280/64) ≤ 485165196 := by
  have h := Second.Frames.exp_lt_integer (a:=1280) (b:=64) (n:=485165196)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
end

/- Wide57Cuts -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc62 : Space.Arc.TailBill 92 1280 1238461 121257 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short62_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (92/16) (1280/64)) ≤ 1.238461 := by
  have h := (arc62.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short62_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (92/16) (1280/64)) ⌊exp (1280/64)⌋₊ ≤
    0.121257 * exp (1280/64) := by
  have h := (arc62.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short62_ceiling : exp (1280/64) ≤ 485165196 := by
  have h := Second.Frames.exp_lt_integer (a:=1280) (b:=64) (n:=485165196)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc63 : Space.Arc.TailBill 92 1280 1238461 121257 := arc62
set_option maxRecDepth 131072 in
abbrev short63_mass := short62_mass
set_option maxRecDepth 131072 in
abbrev short63_spacing := short62_spacing
set_option maxRecDepth 131072 in
abbrev short63_ceiling := short62_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc64 : Space.Arc.TailBill 92 1344 1287269 114226 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short64_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (92/16) (1344/64)) ≤ 1.287269 := by
  have h := (arc64.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short64_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (92/16) (1344/64)) ⌊exp (1344/64)⌋₊ ≤
    0.114226 * exp (1344/64) := by
  have h := (arc64.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short64_ceiling : exp (1344/64) ≤ 1318815735 := by
  have h := Second.Frames.exp_lt_integer (a:=1344) (b:=64) (n:=1318815735)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc65 : Space.Arc.TailBill 92 1344 1287269 114226 := arc64
set_option maxRecDepth 131072 in
abbrev short65_mass := short64_mass
set_option maxRecDepth 131072 in
abbrev short65_spacing := short64_spacing
set_option maxRecDepth 131072 in
abbrev short65_ceiling := short64_ceiling
set_option maxRecDepth 131072 in
theorem arc66 : Space.Arc.TailBill 92 1344 1287269 114226 := arc64
set_option maxRecDepth 131072 in
abbrev short66_mass := short64_mass
set_option maxRecDepth 131072 in
abbrev short66_spacing := short64_spacing
set_option maxRecDepth 131072 in
abbrev short66_ceiling := short64_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc67 : Space.Arc.TailBill 100 1408 1255667 107904 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short67_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (100/16) (1408/64)) ≤ 1.255667 := by
  have h := (arc67.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short67_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (100/16) (1408/64)) ⌊exp (1408/64)⌋₊ ≤
    0.107904 * exp (1408/64) := by
  have h := (arc67.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short67_ceiling : exp (1408/64) ≤ 3584912847 := by
  have h := Second.Frames.exp_lt_integer (a:=1408) (b:=64) (n:=3584912847)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc68 : Space.Arc.TailBill 100 1408 1255667 107904 := arc67
set_option maxRecDepth 131072 in
abbrev short68_mass := short67_mass
set_option maxRecDepth 131072 in
abbrev short68_spacing := short67_spacing
set_option maxRecDepth 131072 in
abbrev short68_ceiling := short67_ceiling
set_option maxRecDepth 131072 in
theorem arc69 : Space.Arc.TailBill 100 1408 1255667 107904 := arc67
set_option maxRecDepth 131072 in
abbrev short69_mass := short67_mass
set_option maxRecDepth 131072 in
abbrev short69_spacing := short67_spacing
set_option maxRecDepth 131072 in
abbrev short69_ceiling := short67_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc70 : Space.Arc.TailBill 100 1472 1300134 102314 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short70_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (100/16) (1472/64)) ≤ 1.300134 := by
  have h := (arc70.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short70_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (100/16) (1472/64)) ⌊exp (1472/64)⌋₊ ≤
    0.102314 * exp (1472/64) := by
  have h := (arc70.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short70_ceiling : exp (1472/64) ≤ 9744803447 := by
  have h := Second.Frames.exp_lt_integer (a:=1472) (b:=64) (n:=9744803447)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc71 : Space.Arc.TailBill 100 1472 1300134 102314 := arc70
set_option maxRecDepth 131072 in
abbrev short71_mass := short70_mass
set_option maxRecDepth 131072 in
abbrev short71_spacing := short70_spacing
set_option maxRecDepth 131072 in
abbrev short71_ceiling := short70_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc72 : Space.Arc.TailBill 108 1472 1225458 102275 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short72_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (108/16) (1472/64)) ≤ 1.225458 := by
  have h := (arc72.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short72_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (108/16) (1472/64)) ⌊exp (1472/64)⌋₊ ≤
    0.102275 * exp (1472/64) := by
  have h := (arc72.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short72_ceiling : exp (1472/64) ≤ 9744803447 := by
  have h := Second.Frames.exp_lt_integer (a:=1472) (b:=64) (n:=9744803447)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc73 : Space.Arc.TailBill 108 1536 1268032 97257 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short73_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (108/16) (1536/64)) ≤ 1.268032 := by
  have h := (arc73.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short73_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (108/16) (1536/64)) ⌊exp (1536/64)⌋₊ ≤
    0.097257 * exp (1536/64) := by
  have h := (arc73.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short73_ceiling : exp (1536/64) ≤ 26489122130 := by
  have h := Second.Frames.exp_lt_integer (a:=1536) (b:=64) (n:=26489122130)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc74 : Space.Arc.TailBill 108 1536 1268032 97257 := arc73
set_option maxRecDepth 131072 in
abbrev short74_mass := short73_mass
set_option maxRecDepth 131072 in
abbrev short74_spacing := short73_spacing
set_option maxRecDepth 131072 in
abbrev short74_ceiling := short73_ceiling
set_option maxRecDepth 131072 in
theorem arc75 : Space.Arc.TailBill 108 1536 1268032 97257 := arc73
set_option maxRecDepth 131072 in
abbrev short75_mass := short73_mass
set_option maxRecDepth 131072 in
abbrev short75_spacing := short73_spacing
set_option maxRecDepth 131072 in
abbrev short75_ceiling := short73_ceiling
set_option maxRecDepth 131072 in
theorem arc76 : Space.Arc.TailBill 108 1536 1268032 97257 := arc73
set_option maxRecDepth 131072 in
abbrev short76_mass := short73_mass
set_option maxRecDepth 131072 in
abbrev short76_spacing := short73_spacing
set_option maxRecDepth 131072 in
abbrev short76_ceiling := short73_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc77 : Space.Arc.TailBill 116 1600 1240247 92696 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short77_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (116/16) (1600/64)) ≤ 1.240247 := by
  have h := (arc77.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short77_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (116/16) (1600/64)) ⌊exp (1600/64)⌋₊ ≤
    0.092696 * exp (1600/64) := by
  have h := (arc77.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short77_ceiling : exp (1600/64) ≤ 72004899338 := by
  have h := Second.Frames.exp_lt_integer (a:=1600) (b:=64) (n:=72004899338)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc78 : Space.Arc.TailBill 116 1600 1240247 92696 := arc77
set_option maxRecDepth 131072 in
abbrev short78_mass := short77_mass
set_option maxRecDepth 131072 in
abbrev short78_spacing := short77_spacing
set_option maxRecDepth 131072 in
abbrev short78_ceiling := short77_ceiling
set_option maxRecDepth 131072 in
theorem arc79 : Space.Arc.TailBill 116 1600 1240247 92696 := arc77
set_option maxRecDepth 131072 in
abbrev short79_mass := short77_mass
set_option maxRecDepth 131072 in
abbrev short79_spacing := short77_spacing
set_option maxRecDepth 131072 in
abbrev short79_ceiling := short77_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc80 : Space.Arc.TailBill 116 1664 1279480 88570 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short80_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (116/16) (1664/64)) ≤ 1.279480 := by
  have h := (arc80.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short80_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (116/16) (1664/64)) ⌊exp (1664/64)⌋₊ ≤
    0.088570 * exp (1664/64) := by
  have h := (arc80.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short80_ceiling : exp (1664/64) ≤ 195729609429 := by
  have h := Second.Frames.exp_lt_integer (a:=1664) (b:=64) (n:=195729609429)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc81 : Space.Arc.TailBill 116 1664 1279480 88570 := arc80
set_option maxRecDepth 131072 in
abbrev short81_mass := short80_mass
set_option maxRecDepth 131072 in
abbrev short81_spacing := short80_spacing
set_option maxRecDepth 131072 in
abbrev short81_ceiling := short80_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc82 : Space.Arc.TailBill 124 1664 1211969 88557 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short82_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (124/16) (1664/64)) ≤ 1.211969 := by
  have h := (arc82.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short82_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (124/16) (1664/64)) ⌊exp (1664/64)⌋₊ ≤
    0.088557 * exp (1664/64) := by
  have h := (arc82.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short82_ceiling : exp (1664/64) ≤ 195729609429 := by
  have h := Second.Frames.exp_lt_integer (a:=1664) (b:=64) (n:=195729609429)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc83 : Space.Arc.TailBill 124 1728 1249721 84790 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short83_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (124/16) (1728/64)) ≤ 1.249721 := by
  have h := (arc83.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short83_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (124/16) (1728/64)) ⌊exp (1728/64)⌋₊ ≤
    0.084790 * exp (1728/64) := by
  have h := (arc83.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short83_ceiling : exp (1728/64) ≤ 532048240602 := by
  have h := Second.Frames.exp_lt_integer (a:=1728) (b:=64) (n:=532048240602)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc84 : Space.Arc.TailBill 124 1728 1249721 84790 := arc83
set_option maxRecDepth 131072 in
abbrev short84_mass := short83_mass
set_option maxRecDepth 131072 in
abbrev short84_spacing := short83_spacing
set_option maxRecDepth 131072 in
abbrev short84_ceiling := short83_ceiling
set_option maxRecDepth 131072 in
theorem arc85 : Space.Arc.TailBill 124 1728 1249721 84790 := arc83
set_option maxRecDepth 131072 in
abbrev short85_mass := short83_mass
set_option maxRecDepth 131072 in
abbrev short85_spacing := short83_spacing
set_option maxRecDepth 131072 in
abbrev short85_ceiling := short83_ceiling
set_option maxRecDepth 131072 in
theorem arc86 : Space.Arc.TailBill 124 1728 1249721 84790 := arc83
set_option maxRecDepth 131072 in
abbrev short86_mass := short83_mass
set_option maxRecDepth 131072 in
abbrev short86_spacing := short83_spacing
set_option maxRecDepth 131072 in
abbrev short86_ceiling := short83_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc87 : Space.Arc.TailBill 124 1792 1286099 81334 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short87_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (124/16) (1792/64)) ≤ 1.286099 := by
  have h := (arc87.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short87_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (124/16) (1792/64)) ⌊exp (1792/64)⌋₊ ≤
    0.081334 * exp (1792/64) := by
  have h := (arc87.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short87_ceiling : exp (1792/64) ≤ 1446257064292 := by
  have h := Second.Frames.exp_lt_integer (a:=1792) (b:=64) (n:=1446257064292)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc88 : Space.Arc.TailBill 124 1792 1286099 81334 := arc87
set_option maxRecDepth 131072 in
abbrev short88_mass := short87_mass
set_option maxRecDepth 131072 in
abbrev short88_spacing := short87_spacing
set_option maxRecDepth 131072 in
abbrev short88_ceiling := short87_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc89 : Space.Arc.TailBill 132 1792 1223852 81328 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short89_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (132/16) (1792/64)) ≤ 1.223852 := by
  have h := (arc89.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short89_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (132/16) (1792/64)) ⌊exp (1792/64)⌋₊ ≤
    0.081328 * exp (1792/64) := by
  have h := (arc89.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short89_ceiling : exp (1792/64) ≤ 1446257064292 := by
  have h := Second.Frames.exp_lt_integer (a:=1792) (b:=64) (n:=1446257064292)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc90 : Space.Arc.TailBill 132 1856 1258953 78147 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short90_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (132/16) (1856/64)) ≤ 1.258953 := by
  have h := (arc90.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short90_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (132/16) (1856/64)) ⌊exp (1856/64)⌋₊ ≤
    0.078147 * exp (1856/64) := by
  have h := (arc90.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short90_ceiling : exp (1856/64) ≤ 3931334297145 := by
  have h := Second.Frames.exp_lt_integer (a:=1856) (b:=64) (n:=3931334297145)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc91 : Space.Arc.TailBill 132 1856 1258953 78147 := arc90
set_option maxRecDepth 131072 in
abbrev short91_mass := short90_mass
set_option maxRecDepth 131072 in
abbrev short91_spacing := short90_spacing
set_option maxRecDepth 131072 in
abbrev short91_ceiling := short90_ceiling
set_option maxRecDepth 131072 in
theorem arc92 : Space.Arc.TailBill 132 1856 1258953 78147 := arc90
set_option maxRecDepth 131072 in
abbrev short92_mass := short90_mass
set_option maxRecDepth 131072 in
abbrev short92_spacing := short90_spacing
set_option maxRecDepth 131072 in
abbrev short92_ceiling := short90_ceiling
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc93 : Space.Arc.TailBill 132 1920 1292863 75208 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short93_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (132/16) (1920/64)) ≤ 1.292863 := by
  have h := (arc93.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short93_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (132/16) (1920/64)) ⌊exp (1920/64)⌋₊ ≤
    0.075208 * exp (1920/64) := by
  have h := (arc93.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short93_ceiling : exp (1920/64) ≤ 10686474581525 := by
  have h := Second.Frames.exp_lt_integer (a:=1920) (b:=64) (n:=10686474581525)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc94 : Space.Arc.TailBill 132 1920 1292863 75208 := arc93
set_option maxRecDepth 131072 in
abbrev short94_mass := short93_mass
set_option maxRecDepth 131072 in
abbrev short94_spacing := short93_spacing
set_option maxRecDepth 131072 in
abbrev short94_ceiling := short93_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc95 : Space.Arc.TailBill 140 1920 1234584 75205 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short95_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (140/16) (1920/64)) ≤ 1.234584 := by
  have h := (arc95.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short95_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (140/16) (1920/64)) ⌊exp (1920/64)⌋₊ ≤
    0.075205 * exp (1920/64) := by
  have h := (arc95.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short95_ceiling : exp (1920/64) ≤ 10686474581525 := by
  have h := Second.Frames.exp_lt_integer (a:=1920) (b:=64) (n:=10686474581525)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc96 : Space.Arc.TailBill 140 1984 1267382 72482 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short96_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (140/16) (1984/64)) ≤ 1.267382 := by
  have h := (arc96.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short96_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (140/16) (1984/64)) ⌊exp (1984/64)⌋₊ ≤
    0.072482 * exp (1984/64) := by
  have h := (arc96.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short96_ceiling : exp (1984/64) ≤ 29048849665248 := by
  have h := Second.Frames.exp_lt_integer (a:=1984) (b:=64) (n:=29048849665248)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc97 : Space.Arc.TailBill 140 1984 1267382 72482 := arc96
set_option maxRecDepth 131072 in
abbrev short97_mass := short96_mass
set_option maxRecDepth 131072 in
abbrev short97_spacing := short96_spacing
set_option maxRecDepth 131072 in
abbrev short97_ceiling := short96_ceiling
set_option maxRecDepth 131072 in
theorem arc98 : Space.Arc.TailBill 140 1984 1267382 72482 := arc96
set_option maxRecDepth 131072 in
abbrev short98_mass := short96_mass
set_option maxRecDepth 131072 in
abbrev short98_spacing := short96_spacing
set_option maxRecDepth 131072 in
abbrev short98_ceiling := short96_ceiling
end ChenLoghat.WindowWide
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier SignedReflection.Targets
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc99 : Space.Arc.TailBill 148 1984 1211906 72480 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short99_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (148/16) (1984/64)) ≤ 1.211906 := by
  have h := (arc99.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short99_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (148/16) (1984/64)) ⌊exp (1984/64)⌋₊ ≤
    0.072480 * exp (1984/64) := by
  have h := (arc99.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short99_ceiling : exp (1984/64) ≤ 29048849665248 := by
  have h := Second.Frames.exp_lt_integer (a:=1984) (b:=64) (n:=29048849665248)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem arc100 : Space.Arc.TailBill 148 2048 1243663 69950 := by
  apply Wide.Allowance.SpanMemo.arc
  unfold Wide.Allowance.SpanMemo.tail
  decide +kernel
set_option maxRecDepth 131072 in
theorem short100_mass (g : GRH) (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (148/16) (2048/64)) ≤ 1.243663 := by
  have h := (arc100.apply g N).1
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short100_spacing (g : GRH) (N : ℕ) :
    spacing (Blend.shortPrimes N (148/16) (2048/64)) ⌊exp (2048/64)⌋₊ ≤
    0.069950 * exp (2048/64) := by
  have h := (arc100.apply g N).2
  norm_num at h ⊢
  exact h
set_option maxRecDepth 131072 in
theorem short100_ceiling : exp (2048/64) ≤ 78962960182681 := by
  have h := Second.Frames.exp_lt_integer (a:=2048) (b:=64) (n:=78962960182681)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 131072 in
theorem arc101 : Space.Arc.TailBill 148 2048 1243663 69950 := arc100
set_option maxRecDepth 131072 in
abbrev short101_mass := short100_mass
set_option maxRecDepth 131072 in
abbrev short101_spacing := short100_spacing
set_option maxRecDepth 131072 in
abbrev short101_ceiling := short100_ceiling
set_option maxRecDepth 131072 in
theorem arc102 : Space.Arc.TailBill 148 2048 1243663 69950 := arc100
set_option maxRecDepth 131072 in
abbrev short102_mass := short100_mass
set_option maxRecDepth 131072 in
abbrev short102_spacing := short100_spacing
set_option maxRecDepth 131072 in
abbrev short102_ceiling := short100_ceiling
end ChenLoghat.WindowWide
end
end

/- Wide57Bills116 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet77a : Sheet :=
  ⟨116,1600,1671,24,0,4865,4928,102,lo102,hi102,
    0x36ec200036d7b00036c3500036aef000369a9000368630003671d000365d8000364920003634d00036207000360c200035f7d00035e3800035cf300035baf00035a6a00035926000357e10003569d0003555900035415000352d10003518d0003504900034f0600034dc200034c7f00034b3c000349f8000348b50003477300034630000344ed000343ab000342680003412600033fe400033ea200033d6000033c1e00033adc0003399b0003385900033718000335d6000334950003335400033213000330d300032f9200032e5200032d1100032bd100032a910003295100032811000326d1000325910003245200032312000321d30003209400031f55⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified77a : sheet77a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet78a : Sheet :=
  ⟨116,1600,1693,24,0,4929,4992,102,lo102,hi102,
    0x37cf500037bb000037a6c00037927000377e30003769f0003755a00037416000372d20003718f0003704b00036f0700036dc400036c8000036b3d000369fa000368b70003677400036631000364ee000363ac000362690003612700035fe400035ea200035d6000035c1e00035adc0003599b0003585900035717000355d6000354950003535400035212000350d200034f9100034e5000034d0f00034bcf00034a8e0003494e0003480e000346ce0003458e0003444e0003430f000341cf0003409000033f5000033e1100033cd200033b9300033a5400033915000337d7000336980003355a0003341b000332dd0003319f0003306100032f2300032de6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified78a : sheet78a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet79a : Sheet :=
  ⟨116,1600,1720,20,0,4993,5056,102,lo102,hi102,
    0x381e9000380a700037f6500037e2400037ce200037ba100037a5f0003791e000377dc0003769b0003755a00037419000372d9000371980003705700036f1700036dd600036c9600036b5600036a16000368d6000367960003665600036517000363d700036298000361590003601900035eda00035d9b00035c5c00035b1e000359df000358a00003576200035624000354e6000353a7000352690003512c00034fee00034eb000034d7300034c3500034af8000349bb0003487e0003474100034604000344c70003438a0003424e0003411100033fd500033e9900033d5d00033c2100033ae5000339a90003386e00033732000335f7000334bb00033380⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified79a : sheet79a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet80a : Sheet :=
  ⟨116,1664,1738,24,0,5057,5120,102,lo102,hi102,
    0x395ed000394ac0003936b0003922a000390e900038fa900038e6800038d2700038be700038aa70003896600038826000386e6000385a60003846700038327000381e7000380a800037f6800037e2900037cea00037bab00037a6c0003792d000377ee000376b00003757100037433000372f4000371b60003707800036f3a00036dfc00036cbe00036b8000036a4300036905000367c80003668a0003654d00036410000362d3000361960003605900035f1d00035de000035ca400035b6700035a2b000358ef000357b3000356770003553b00035400000352c4000351890003504d00034f1200034dd700034c9c00034b6100034a26000348eb000347b1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified80a : sheet80a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet81a : Sheet :=
  ⟨116,1664,1760,24,0,5121,5184,102,lo102,hi102,
    0x3a3bc0003a27c0003a13d00039ffd00039ebe00039d7f00039c4000039b01000399c2000398830003974500039606000394c8000393890003924b0003910d00038fcf00038e9100038d5300038c1500038ad80003899a0003885d0003871f000385e2000384a5000383680003822b000380ee00037fb100037e7400037d3800037bfb00037abf00037983000378470003770b000375cf00037493000373570003721c000370e000036fa500036e6900036d2e00036bf300036ab80003697d0003684200036707000365cd00036492000363580003621e000360e400035fa900035e6f00035d3600035bfc00035ac2000359890003584f00035716000355dd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified81a : sheet81a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price77a (i : ℕ) := sheet77a.due i
set_option maxRecDepth 32768 in
theorem primary77a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1695/64) (hh : c.h = 24/64)
    (hd : 4865 ≤ d) (hd' : d ≤ 4928) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price77a (d-4865):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet77a c := by
    constructor
    · norm_num [sheet77a,hy]
    · norm_num [sheet77a,hh]
  have hx := certified77a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet77a.z : ℝ) = 116 := by norm_num [sheet77a]
  have hk : (sheet77a.k : ℝ) = 1600 := by norm_num [sheet77a]
  rw [hz,hk] at hx
  exact hx hμ
def price78a (i : ℕ) := sheet78a.due i
set_option maxRecDepth 32768 in
theorem primary78a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1717/64) (hh : c.h = 24/64)
    (hd : 4929 ≤ d) (hd' : d ≤ 4992) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price78a (d-4929):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet78a c := by
    constructor
    · norm_num [sheet78a,hy]
    · norm_num [sheet78a,hh]
  have hx := certified78a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet78a.z : ℝ) = 116 := by norm_num [sheet78a]
  have hk : (sheet78a.k : ℝ) = 1600 := by norm_num [sheet78a]
  rw [hz,hk] at hx
  exact hx hμ
def price79a (i : ℕ) := sheet79a.due i
set_option maxRecDepth 32768 in
theorem primary79a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1740/64) (hh : c.h = 20/64)
    (hd : 4993 ≤ d) (hd' : d ≤ 5056) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price79a (d-4993):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet79a c := by
    constructor
    · norm_num [sheet79a,hy]
    · norm_num [sheet79a,hh]
  have hx := certified79a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (116/16) (1600/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet79a.z : ℝ) = 116 := by norm_num [sheet79a]
  have hk : (sheet79a.k : ℝ) = 1600 := by norm_num [sheet79a]
  rw [hz,hk] at hx
  exact hx hμ
def price80a (i : ℕ) := sheet80a.due i
set_option maxRecDepth 32768 in
theorem primary80a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1762/64) (hh : c.h = 24/64)
    (hd : 5057 ≤ d) (hd' : d ≤ 5120) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (116/16) (1664/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (116/16) (1664/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price80a (d-5057):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet80a c := by
    constructor
    · norm_num [sheet80a,hy]
    · norm_num [sheet80a,hh]
  have hx := certified80a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (116/16) (1664/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet80a.z : ℝ) = 116 := by norm_num [sheet80a]
  have hk : (sheet80a.k : ℝ) = 1664 := by norm_num [sheet80a]
  rw [hz,hk] at hx
  exact hx hμ
def price81a (i : ℕ) := sheet81a.due i
set_option maxRecDepth 32768 in
theorem primary81a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1784/64) (hh : c.h = 24/64)
    (hd : 5121 ≤ d) (hd' : d ≤ 5184) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (116/16) (1664/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (116/16) (1664/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price81a (d-5121):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet81a c := by
    constructor
    · norm_num [sheet81a,hy]
    · norm_num [sheet81a,hh]
  have hx := certified81a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (116/16) (1664/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet81a.z : ℝ) = 116 := by norm_num [sheet81a]
  have hk : (sheet81a.k : ℝ) = 1664 := by norm_num [sheet81a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills108 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet72a : Sheet :=
  ⟨108,1472,1560,24,0,4545,4608,102,lo102,hi102,
    0x37255000370f800036f9a00036e3d00036ce000036b8300036a26000368c90003676d00036610000364b400036357000361fb0003609f00035f4400035de800035c8c00035b31000359d50003587a0003571f000355c4000354690003530f000351b40003505a00034eff00034da500034c4b00034af1000349980003483e000346e50003458b00034432000342d9000341800003402700033ece00033d7600033c1d00033ac50003396d00033815000336bd000335650003340e000332b60003315f0003300800032eb100032d5a00032c0300032aac0003295600032800000326a900032553000323fd000322a80003215200031ffc00031ea700031d52⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified72a : sheet72a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet73a : Sheet :=
  ⟨108,1536,1580,26,0,4609,4672,102,lo102,hi102,
    0x384c80003836b0003820f000380b400037f5800037dfc00037ca100037b45000379ea0003788f00037734000375d90003747e00037324000371c90003706f00036f1500036dba00036c6000036b07000369ad00036853000366fa000365a000036447000362ee000361950003603c00035ee300035d8b00035c3200035ada000359820003582a000356d20003557a00035422000352ca000351730003501c00034ec400034d6d00034c1600034ac00003496900034812000346bc000345660003440f000342b9000341640003400e00033eb800033d6300033c0d00033ab8000339630003380e000336b90003356400033410000332bb0003316700033013⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified73a : sheet73a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet74a : Sheet :=
  ⟨108,1536,1604,24,0,4673,4736,102,lo102,hi102,
    0x3908100038f2700038dcd00038c7400038b1a000389c1000388670003870e000385b50003845d00038304000381ab0003805300037efa00037da200037c4a00037af20003799a00037842000376ea000375930003743c000372e40003718d0003703600036edf00036d8800036c3200036adb000369850003682e000366d8000365820003642c000362d6000361810003602b00035ed500035d8000035c2b00035ad6000359810003582c000356d7000355830003542e000352da000351860003503200034ede00034d8a00034c3600034ae30003498f0003483c000346e90003459600034443000342f00003419e0003404b00033ef900033da600033c54⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified74a : sheet74a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet75a : Sheet :=
  ⟨108,1536,1626,24,0,4737,4800,102,lo102,hi102,
    0x39f5a00039e0200039cab00039b53000399fb000398a40003974c000395f50003949e00039347000391f00003909900038f4200038dec00038c9500038b3f000389e9000388930003873d000385e7000384910003833b000381e60003809000037f3b00037de600037c9100037b3c000379e7000378920003773e000375e90003749500037341000371ed0003709900036f4500036df100036c9d00036b4a000369f6000368a300036750000365fd000364aa0003635700036205000360b200035f6000035e0d00035cbb00035b6900035a17000358c50003577400035622000354d10003537f0003522e000350dd00034f8c00034e3b00034ceb00034b9a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified75a : sheet75a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet76a : Sheet :=
  ⟨108,1536,1655,20,0,4801,4864,102,lo102,hi102,
    0x39df900039ca500039b51000399fe000398aa0003975600039603000394af0003935c00039209000390b600038f6300038e1000038cbd00038b6a00038a18000388c50003877300038621000384cf0003837d0003822b000380d900037f8800037e3600037ce500037b9400037a42000378f1000377a000037650000374ff000373ae0003725e0003710e00036fbd00036e6d00036d1d00036bcd00036a7e0003692e000367df0003668f00036540000363f1000362a2000361530003600400035eb500035d6700035c1800035aca0003597c0003582e000356e00003559200035444000352f7000351a90003505c00034f0e00034dc100034c7400034b28⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified76a : sheet76a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price72a (i : ℕ) := sheet72a.due i
set_option maxRecDepth 32768 in
theorem primary72a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1584/64) (hh : c.h = 24/64)
    (hd : 4545 ≤ d) (hd' : d ≤ 4608) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (108/16) (1472/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (108/16) (1472/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price72a (d-4545):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet72a c := by
    constructor
    · norm_num [sheet72a,hy]
    · norm_num [sheet72a,hh]
  have hx := certified72a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (108/16) (1472/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet72a.z : ℝ) = 108 := by norm_num [sheet72a]
  have hk : (sheet72a.k : ℝ) = 1472 := by norm_num [sheet72a]
  rw [hz,hk] at hx
  exact hx hμ
def price73a (i : ℕ) := sheet73a.due i
set_option maxRecDepth 32768 in
theorem primary73a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1606/64) (hh : c.h = 26/64)
    (hd : 4609 ≤ d) (hd' : d ≤ 4672) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price73a (d-4609):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet73a c := by
    constructor
    · norm_num [sheet73a,hy]
    · norm_num [sheet73a,hh]
  have hx := certified73a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet73a.z : ℝ) = 108 := by norm_num [sheet73a]
  have hk : (sheet73a.k : ℝ) = 1536 := by norm_num [sheet73a]
  rw [hz,hk] at hx
  exact hx hμ
def price74a (i : ℕ) := sheet74a.due i
set_option maxRecDepth 32768 in
theorem primary74a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1628/64) (hh : c.h = 24/64)
    (hd : 4673 ≤ d) (hd' : d ≤ 4736) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price74a (d-4673):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet74a c := by
    constructor
    · norm_num [sheet74a,hy]
    · norm_num [sheet74a,hh]
  have hx := certified74a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet74a.z : ℝ) = 108 := by norm_num [sheet74a]
  have hk : (sheet74a.k : ℝ) = 1536 := by norm_num [sheet74a]
  rw [hz,hk] at hx
  exact hx hμ
def price75a (i : ℕ) := sheet75a.due i
set_option maxRecDepth 32768 in
theorem primary75a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1650/64) (hh : c.h = 24/64)
    (hd : 4737 ≤ d) (hd' : d ≤ 4800) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price75a (d-4737):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet75a c := by
    constructor
    · norm_num [sheet75a,hy]
    · norm_num [sheet75a,hh]
  have hx := certified75a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet75a.z : ℝ) = 108 := by norm_num [sheet75a]
  have hk : (sheet75a.k : ℝ) = 1536 := by norm_num [sheet75a]
  rw [hz,hk] at hx
  exact hx hμ
def price76a (i : ℕ) := sheet76a.due i
set_option maxRecDepth 32768 in
theorem primary76a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1675/64) (hh : c.h = 20/64)
    (hd : 4801 ≤ d) (hd' : d ≤ 4864) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price76a (d-4801):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet76a c := by
    constructor
    · norm_num [sheet76a,hy]
    · norm_num [sheet76a,hh]
  have hx := certified76a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (108/16) (1536/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet76a.z : ℝ) = 108 := by norm_num [sheet76a]
  have hk : (sheet76a.k : ℝ) = 1536 := by norm_num [sheet76a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills100 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet67a : Sheet :=
  ⟨100,1408,1444,28,0,4225,4288,102,lo102,hi102,
    0x38266000380ec00037f7200037df800037c7f00037b050003798c000378120003769900037520000373a70003722f000370b600036f3e00036dc600036c4d00036ad50003695e000367e60003666f000364f700036380000362090003609200035f1b00035da500035c2e00035ab800035942000357cc00035656000354e00003536b000351f50003508000034f0b00034d9600034c2100034aad00034938000347c400034650000344dc00034368000341f40003408100033f0d00033d9a00033c2700033ab400033941000337cf0003365c000334ea00033378000332060003309400032f2300032db100032c4000032acf0003295e000327ed0003267c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified67a : sheet67a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet68a : Sheet :=
  ⟨100,1408,1468,26,0,4289,4352,102,lo102,hi102,
    0x38f1100038d9900038c2200038aab00038934000387bd00038646000384d000038359000381e30003806d00037ef700037d8100037c0b00037a9600037920000377ab00037636000374c10003734c000371d70003706300036eee00036d7a00036c0600036a920003691e000367aa00036637000364c300036350000361dd0003606a00035ef700035d8400035c1200035aa00003592d000357bb00035649000354d700035366000351f40003508300034f1200034da100034c3000034abf0003494e000347de0003466e000344fe0003438e0003421e000340ae00033f3f00033dcf00033c6000033af10003398200033813000336a500033536000333c8⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified68a : sheet68a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet69a : Sheet :=
  ⟨100,1408,1495,22,0,4353,4416,102,lo102,hi102,
    0x394920003931e000391ab0003903700038ec400038d5100038bdd00038a6b000388f80003878500038613000384a00003832e000381bc0003804a00037ed800037d6600037bf500037a8300037912000377a100037630000374bf0003734e000371de0003706d00036efd00036d8d00036c1d00036aad0003693d000367ce0003665e000364ef0003638000036211000360a200035f3300035dc500035c5600035ae80003597a0003580c0003569e00035530000353c300035255000350e800034f7b00034e0e00034ca100034b34000349c80003485b000346ef0003458300034417000342ab0003414000033fd400033e6900033cfe00033b9300033a28⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified69a : sheet69a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet70a : Sheet :=
  ⟨100,1472,1513,26,0,4417,4480,102,lo102,hi102,
    0x3ab800003aa0d0003a89b0003a7290003a5b70003a4450003a2d30003a16100039fef00039e7e00039d0c00039b9b00039a2a000398b900039748000395d800039467000392f7000391860003901600038ea600038d3600038bc600038a57000388e70003877800038609000384990003832a000381bc0003804d00037ede00037d7000037c0200037a9300037925000377b80003764a000374dc0003736f000372010003709400036f2700036dba00036c4d00036ae100036974000368080003669c00036530000363c400036258000360ec00035f8100035e1500035caa00035b3f000359d400035869000356fe000355940003542a000352bf00035155⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified70a : sheet70a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet71a : Sheet :=
  ⟨100,1472,1537,24,0,4481,4544,102,lo102,hi102,
    0x3b7ba0003b64a0003b4db0003b36b0003b1fb0003b08c0003af1d0003adae0003ac3f0003aad00003a9610003a7f20003a6840003a5150003a3a70003a2390003a0cb00039f5d00039def00039c8200039b14000399a70003983a000396cc0003955f000393f3000392860003911900038fad00038e4000038cd400038b68000389fc0003889000038725000385b90003844e000382e2000381770003800c00037ea100037d3700037bcc00037a62000378f70003778d00037623000374b90003734f000371e50003707c00036f1200036da900036c4000036ad70003696e000368050003669d00036534000363cc00036264000360fc00035f9400035e2c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified71a : sheet71a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price67a (i : ℕ) := sheet67a.due i
set_option maxRecDepth 32768 in
theorem primary67a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1472/64) (hh : c.h = 28/64)
    (hd : 4225 ≤ d) (hd' : d ≤ 4288) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price67a (d-4225):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet67a c := by
    constructor
    · norm_num [sheet67a,hy]
    · norm_num [sheet67a,hh]
  have hx := certified67a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet67a.z : ℝ) = 100 := by norm_num [sheet67a]
  have hk : (sheet67a.k : ℝ) = 1408 := by norm_num [sheet67a]
  rw [hz,hk] at hx
  exact hx hμ
def price68a (i : ℕ) := sheet68a.due i
set_option maxRecDepth 32768 in
theorem primary68a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1494/64) (hh : c.h = 26/64)
    (hd : 4289 ≤ d) (hd' : d ≤ 4352) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price68a (d-4289):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet68a c := by
    constructor
    · norm_num [sheet68a,hy]
    · norm_num [sheet68a,hh]
  have hx := certified68a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet68a.z : ℝ) = 100 := by norm_num [sheet68a]
  have hk : (sheet68a.k : ℝ) = 1408 := by norm_num [sheet68a]
  rw [hz,hk] at hx
  exact hx hμ
def price69a (i : ℕ) := sheet69a.due i
set_option maxRecDepth 32768 in
theorem primary69a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1517/64) (hh : c.h = 22/64)
    (hd : 4353 ≤ d) (hd' : d ≤ 4416) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price69a (d-4353):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet69a c := by
    constructor
    · norm_num [sheet69a,hy]
    · norm_num [sheet69a,hh]
  have hx := certified69a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (100/16) (1408/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet69a.z : ℝ) = 100 := by norm_num [sheet69a]
  have hk : (sheet69a.k : ℝ) = 1408 := by norm_num [sheet69a]
  rw [hz,hk] at hx
  exact hx hμ
def price70a (i : ℕ) := sheet70a.due i
set_option maxRecDepth 32768 in
theorem primary70a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1539/64) (hh : c.h = 26/64)
    (hd : 4417 ≤ d) (hd' : d ≤ 4480) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (100/16) (1472/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (100/16) (1472/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price70a (d-4417):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet70a c := by
    constructor
    · norm_num [sheet70a,hy]
    · norm_num [sheet70a,hh]
  have hx := certified70a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (100/16) (1472/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet70a.z : ℝ) = 100 := by norm_num [sheet70a]
  have hk : (sheet70a.k : ℝ) = 1472 := by norm_num [sheet70a]
  rw [hz,hk] at hx
  exact hx hμ
def price71a (i : ℕ) := sheet71a.due i
set_option maxRecDepth 32768 in
theorem primary71a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1561/64) (hh : c.h = 24/64)
    (hd : 4481 ≤ d) (hd' : d ≤ 4544) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (100/16) (1472/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (100/16) (1472/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price71a (d-4481):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet71a c := by
    constructor
    · norm_num [sheet71a,hy]
    · norm_num [sheet71a,hh]
  have hx := certified71a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (100/16) (1472/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet71a.z : ℝ) = 100 := by norm_num [sheet71a]
  have hk : (sheet71a.k : ℝ) = 1472 := by norm_num [sheet71a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills148 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet99a : Sheet :=
  ⟨148,1984,2168,18,0,6273,6336,102,lo102,hi102,
    0x364de000363e1000362e3000361e6000360e900035fec00035eef00035df200035cf500035bf800035afb000359ff0003590200035805000357090003560d0003551000035414000353180003521c000351200003502400034f2800034e2c00034d3000034c3400034b3900034a3d00034942000348460003474b0003465000034554000344590003435e00034263000341680003406d00033f7300033e7800033d7d00033c8300033b8800033a8e00033993000338990003379f000336a5000335ab000334b1000333b7000332bd000331c3000330c900032fd000032ed600032ddd00032ce300032bea00032af1000329f7000328fe000328050003270c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified99a : sheet99a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet100a : Sheet :=
  ⟨148,2048,2188,20,0,6337,6400,102,lo102,hi102,
    0x3726c0003716f0003707200036f7600036e7900036d7d00036c8000036b8400036a880003698c0003689000036794000366980003659c000364a0000363a4000362a9000361ad000360b200035fb600035ebb00035dbf00035cc400035bc900035ace000359d3000358d8000357dd000356e2000355e7000354ec000353f2000352f7000351fd000351020003500800034f0e00034e1300034d1900034c1f00034b2500034a2b00034931000348370003473e000346440003454a00034451000343570003425e000341650003406b00033f7200033e7900033d8000033c8700033b8e00033a950003399d000338a4000337ab000336b3000335ba000334c2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified100a : sheet100a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet101a : Sheet :=
  ⟨148,2048,2210,20,0,6401,6464,102,lo102,hi102,
    0x37d8300037c8700037b8c00037a9000037995000378990003779e000376a2000375a7000374ac000373b1000372b6000371bb000370c000036fc500036eca00036dcf00036cd400036bda00036adf000369e5000368ea000367f0000366f6000365fb00036501000364070003630d00036213000361190003601f00035f2600035e2c00035d3200035c3900035b3f00035a460003594c000358530003575a00035661000355680003546f000353760003527d000351840003508b00034f9300034e9a00034da100034ca900034bb000034ab8000349c0000348c8000347d0000346d7000345df000344e8000343f0000342f8000342000003410900034011⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified101a : sheet101a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet102a : Sheet :=
  ⟨148,2048,2233,20,0,6465,6528,102,lo102,hi102,
    0x3862c00038531000384370003833c00038242000381480003804d00037f5300037e5900037d5f00037c6500037b6b00037a71000379770003787e000377840003768a00037591000374970003739e000372a4000371ab000370b200036fb900036ec000036dc700036cce00036bd500036adc000369e3000368ea000367f2000366f9000366010003650800036410000363170003621f000361270003602f00035f3700035e3f00035d4700035c4f00035b5700035a60000359680003587000035779000356810003558a000354930003539b000352a4000351ad000350b600034fbf00034ec800034dd100034cda00034be400034aed000349f600034900⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified102a : sheet102a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price99a (i : ℕ) := sheet99a.due i
set_option maxRecDepth 32768 in
theorem primary99a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2186/64) (hh : c.h = 18/64)
    (hd : 6273 ≤ d) (hd' : d ≤ 6336) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (148/16) (1984/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (148/16) (1984/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price99a (d-6273):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet99a c := by
    constructor
    · norm_num [sheet99a,hy]
    · norm_num [sheet99a,hh]
  have hx := certified99a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (148/16) (1984/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet99a.z : ℝ) = 148 := by norm_num [sheet99a]
  have hk : (sheet99a.k : ℝ) = 1984 := by norm_num [sheet99a]
  rw [hz,hk] at hx
  exact hx hμ
def price100a (i : ℕ) := sheet100a.due i
set_option maxRecDepth 32768 in
theorem primary100a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2208/64) (hh : c.h = 20/64)
    (hd : 6337 ≤ d) (hd' : d ≤ 6400) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price100a (d-6337):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet100a c := by
    constructor
    · norm_num [sheet100a,hy]
    · norm_num [sheet100a,hh]
  have hx := certified100a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet100a.z : ℝ) = 148 := by norm_num [sheet100a]
  have hk : (sheet100a.k : ℝ) = 2048 := by norm_num [sheet100a]
  rw [hz,hk] at hx
  exact hx hμ
def price101a (i : ℕ) := sheet101a.due i
set_option maxRecDepth 32768 in
theorem primary101a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2230/64) (hh : c.h = 20/64)
    (hd : 6401 ≤ d) (hd' : d ≤ 6464) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price101a (d-6401):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet101a c := by
    constructor
    · norm_num [sheet101a,hy]
    · norm_num [sheet101a,hh]
  have hx := certified101a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet101a.z : ℝ) = 148 := by norm_num [sheet101a]
  have hk : (sheet101a.k : ℝ) = 2048 := by norm_num [sheet101a]
  rw [hz,hk] at hx
  exact hx hμ
def price102a (i : ℕ) := sheet102a.due i
set_option maxRecDepth 32768 in
theorem primary102a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2253/64) (hh : c.h = 20/64)
    (hd : 6465 ≤ d) (hd' : d ≤ 6528) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price102a (d-6465):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet102a c := by
    constructor
    · norm_num [sheet102a,hy]
    · norm_num [sheet102a,hh]
  have hx := certified102a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (148/16) (2048/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet102a.z : ℝ) = 148 := by norm_num [sheet102a]
  have hk : (sheet102a.k : ℝ) = 2048 := by norm_num [sheet102a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills140 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet95a : Sheet :=
  ⟨140,1920,2076,20,0,6017,6080,102,lo102,hi102,
    0x3798b00037881000377760003766b00037560000374560003734b00037241000371370003702c00036f2200036e1800036d0e00036c0400036afa000369f0000368e6000367dd000366d3000365ca000364c0000363b7000362ae000361a40003609b00035f9200035e8900035d8000035c7700035b6f00035a660003595d000358550003574c000356440003553b000354330003532b000352230003511b0003501300034f0b00034e0300034cfc00034bf400034aec000349e5000348de000347d6000346cf000345c8000344c1000343ba000342b3000341ac000340a500033f9f00033e9800033d9100033c8b00033b8500033a7e0003397800033872⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified95a : sheet95a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet96a : Sheet :=
  ⟨140,1984,2099,20,0,6081,6144,102,lo102,hi102,
    0x382b8000381ae000380a500037f9b00037e9200037d8900037c8000037b7600037a6d000379640003785c000377530003764a000375410003743900037330000372280003711f0003701700036f0f00036e0700036cfe00036bf600036aee000369e7000368df000367d7000366cf000365c8000364c0000363b9000362b1000361aa000360a300035f9c00035e9500035d8e00035c8700035b8000035a79000359720003586c000357650003565f00035558000354520003534c00035246000351400003503a00034f3400034e2e00034d2800034c2200034b1d00034a17000349110003480c0003470700034601000344fc000343f7000342f2000341ed⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified96a : sheet96a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet97a : Sheet :=
  ⟨140,1984,2121,20,0,6145,6208,102,lo102,hi102,
    0x38e4c00038d4400038c3c00038b3300038a2b000389230003881b000387120003860a00038503000383fb000382f3000381eb000380e300037fdc00037ed400037dcd00037cc600037bbe00037ab7000379b0000378a9000377a20003769b000375940003748d0003738600037280000371790003707300036f6c00036e6600036d5f00036c5900036b5300036a4d00036947000368410003673b00036635000365300003642a000363240003621f000361190003601400035f0f00035e0a00035d0400035bff00035afa000359f5000358f1000357ec000356e7000355e3000354de000353d9000352d5000351d1000350cc00034fc800034ec400034dc0⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified97a : sheet97a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet98a : Sheet :=
  ⟨140,1984,2143,20,0,6209,6272,102,lo102,hi102,
    0x399ca000398c3000397bb000396b4000395ad000394a50003939e00039297000391900003908900038f8300038e7c00038d7500038c6f00038b6800038a620003895b000388550003874e00038648000385420003843c00038336000382300003812a0003802400037f1f00037e1900037d1300037c0e00037b0800037a03000378fe000377f8000376f3000375ee000374e9000373e4000372df000371da000370d600036fd100036ecc00036dc800036cc300036bbf00036abb000369b6000368b2000367ae000366aa000365a6000364a20003639e0003629b000361970003609300035f9000035e8c00035d8900035c8600035b8200035a7f0003597c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified98a : sheet98a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price95a (i : ℕ) := sheet95a.due i
set_option maxRecDepth 32768 in
theorem primary95a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2096/64) (hh : c.h = 20/64)
    (hd : 6017 ≤ d) (hd' : d ≤ 6080) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (140/16) (1920/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (140/16) (1920/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price95a (d-6017):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet95a c := by
    constructor
    · norm_num [sheet95a,hy]
    · norm_num [sheet95a,hh]
  have hx := certified95a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (140/16) (1920/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet95a.z : ℝ) = 140 := by norm_num [sheet95a]
  have hk : (sheet95a.k : ℝ) = 1920 := by norm_num [sheet95a]
  rw [hz,hk] at hx
  exact hx hμ
def price96a (i : ℕ) := sheet96a.due i
set_option maxRecDepth 32768 in
theorem primary96a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2119/64) (hh : c.h = 20/64)
    (hd : 6081 ≤ d) (hd' : d ≤ 6144) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price96a (d-6081):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet96a c := by
    constructor
    · norm_num [sheet96a,hy]
    · norm_num [sheet96a,hh]
  have hx := certified96a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet96a.z : ℝ) = 140 := by norm_num [sheet96a]
  have hk : (sheet96a.k : ℝ) = 1984 := by norm_num [sheet96a]
  rw [hz,hk] at hx
  exact hx hμ
def price97a (i : ℕ) := sheet97a.due i
set_option maxRecDepth 32768 in
theorem primary97a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2141/64) (hh : c.h = 20/64)
    (hd : 6145 ≤ d) (hd' : d ≤ 6208) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price97a (d-6145):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet97a c := by
    constructor
    · norm_num [sheet97a,hy]
    · norm_num [sheet97a,hh]
  have hx := certified97a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet97a.z : ℝ) = 140 := by norm_num [sheet97a]
  have hk : (sheet97a.k : ℝ) = 1984 := by norm_num [sheet97a]
  rw [hz,hk] at hx
  exact hx hμ
def price98a (i : ℕ) := sheet98a.due i
set_option maxRecDepth 32768 in
theorem primary98a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2163/64) (hh : c.h = 20/64)
    (hd : 6209 ≤ d) (hd' : d ≤ 6272) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price98a (d-6209):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet98a c := by
    constructor
    · norm_num [sheet98a,hy]
    · norm_num [sheet98a,hh]
  have hx := certified98a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (140/16) (1984/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet98a.z : ℝ) = 140 := by norm_num [sheet98a]
  have hk : (sheet98a.k : ℝ) = 1984 := by norm_num [sheet98a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57AP124 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice82a : ℕ := Box.sequence [(10,9),(22,10),(21,11),(22,12),(21,13),(21,14),(22,15),(21,16),(21,17),(21,18),(21,19),(21,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(21,27),(22,28),(22,29),(21,30),(22,31),(21,32),(22,33),(21,34),(22,35),(20,36),(23,37),(22,38),(21,39),(19,40),(23,41),(14,42),(30,43),(21,44),(16,45),(27,46),(16,47),(27,48),(20,49),(20,50),(23,51),(20,52),(22,53),(22,54),(23,55),(23,56),(16,57),(26,58),(16,59),(22,60),(21,61),(20,62),(23,63),(13,64),(33,65),(24,66),(17,67),(23,68),(14,69),(25,70),(2,71)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box82a : SpanBill boxPlan124 496 1807 22 choice82a 15779707938 44568563235423135291725276 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice83a : ℕ := Box.sequence [(18,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(21,15),(22,16),(21,17),(21,18),(21,19),(21,20),(20,21),(21,22),(21,23),(21,24),(21,25),(22,26),(21,27),(21,28),(22,29),(22,30),(21,31),(22,32),(21,33),(22,34),(22,35),(19,36),(23,37),(22,38),(22,39),(19,40),(23,41),(13,42),(30,43),(22,44),(16,45),(26,46),(17,47),(26,48),(21,49),(20,50),(23,51),(19,52),(22,53),(22,54),(24,55),(23,56),(16,57),(26,58),(16,59),(21,60),(21,61),(21,62),(23,63),(13,64),(33,65),(23,66),(18,67),(22,68),(14,69),(20,70)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box83a : SpanBill boxPlan124 496 1829 22 choice83a 15796910965 69392723171027899039183487 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice84a : ℕ := Box.sequence [(11,6),(22,7),(21,8),(22,9),(21,10),(21,11),(22,12),(22,13),(21,14),(21,15),(21,16),(22,17),(21,18),(20,19),(21,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(22,27),(21,28),(22,29),(22,30),(21,31),(22,32),(21,33),(22,34),(21,35),(20,36),(23,37),(22,38),(21,39),(20,40),(23,41),(13,42),(30,43),(21,44),(16,45),(27,46),(17,47),(26,48),(21,49),(19,50),(23,51),(20,52),(22,53),(22,54),(23,55),(24,56),(15,57),(26,58),(17,59),(21,60),(21,61),(21,62),(22,63),(13,64),(34,65),(23,66),(18,67),(22,68),(14,69),(6,70)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box84a : SpanBill boxPlan124 496 1851 22 choice84a 15769229800 117325468946626296454333673 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice85a : ℕ := Box.sequence [(21,5),(21,6),(22,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(21,15),(22,16),(21,17),(21,18),(21,19),(20,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(22,27),(21,28),(22,29),(22,30),(21,31),(22,32),(21,33),(22,34),(22,35),(19,36),(23,37),(22,38),(22,39),(19,40),(23,41),(13,42),(30,43),(22,44),(16,45),(26,46),(17,47),(26,48),(21,49),(19,50),(24,51),(19,52),(22,53),(22,54),(24,55),(23,56),(16,57),(26,58),(16,59),(21,60),(21,61),(21,62),(23,63),(12,64),(34,65),(23,66),(18,67),(22,68),(12,69)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box85a : SpanBill boxPlan124 496 1874 22 choice85a 15793602018 186584224550589676963530312 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice86a : ℕ := Box.sequence [(12,3),(22,4),(21,5),(22,6),(21,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(21,17),(21,18),(21,19),(21,20),(21,21),(20,22),(21,23),(21,24),(22,25),(21,26),(21,27),(22,28),(21,29),(22,30),(22,31),(21,32),(22,33),(21,34),(22,35),(19,36),(24,37),(21,38),(22,39),(19,40),(23,41),(13,42),(31,43),(21,44),(16,45),(26,46),(17,47),(27,48),(20,49),(20,50),(23,51),(20,52),(22,53),(22,54),(23,55),(23,56),(16,57),(26,58),(16,59),(22,60),(21,61),(20,62),(23,63),(13,64),(33,65),(23,66),(18,67),(22,68),(1,69)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box86a : SpanBill boxPlan124 496 1897 18 choice86a 15819689300 310823609839369933227866226 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice87a : ℕ := Box.sequence [(2,1),(21,2),(22,3),(21,4),(22,5),(21,6),(22,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(21,15),(22,16),(21,17),(21,18),(21,19),(20,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(22,27),(21,28),(22,29),(22,30),(21,31),(22,32),(21,33),(22,34),(22,35),(19,36),(23,37),(22,38),(22,39),(19,40),(23,41),(13,42),(30,43),(22,44),(16,45),(26,46),(17,47),(26,48),(21,49),(19,50),(24,51),(19,52),(22,53),(22,54),(24,55),(23,56),(16,57),(26,58),(16,59),(22,60),(20,61),(21,62),(23,63),(12,64),(34,65),(23,66),(18,67),(11,68)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box87a : SpanBill boxPlan124 496 1918 22 choice87a 15795818412 501352504805285624296074690 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice88a : ℕ := Box.sequence [(15,0),(22,1),(21,2),(21,3),(22,4),(21,5),(22,6),(21,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(21,17),(21,18),(21,19),(21,20),(21,21),(20,22),(21,23),(22,24),(21,25),(21,26),(21,27),(22,28),(21,29),(22,30),(22,31),(21,32),(22,33),(21,34),(22,35),(19,36),(24,37),(21,38),(22,39),(19,40),(23,41),(13,42),(31,43),(21,44),(16,45),(27,46),(16,47),(27,48),(20,49),(20,50),(23,51),(20,52),(22,53),(22,54),(23,55),(23,56),(16,57),(26,58),(16,59),(22,60),(21,61),(20,62),(23,63),(13,64),(33,65),(23,66),(17,67)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box88a : SpanBill boxPlan124 496 1940 22 choice88a 15794936578 834385671456554117775406867 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP132 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice89a : ℕ := Box.sequence [(6,7),(22,8),(21,9),(21,10),(22,11),(22,12),(21,13),(21,14),(22,15),(22,16),(21,17),(22,18),(21,19),(21,20),(22,21),(21,22),(21,23),(21,24),(21,25),(21,26),(21,27),(20,28),(21,29),(22,30),(21,31),(21,32),(21,33),(22,34),(22,35),(21,36),(22,37),(20,38),(23,39),(17,40),(25,41),(20,42),(22,43),(23,44),(22,45),(21,46),(20,47),(23,48),(13,49),(30,50),(21,51),(16,52),(27,53),(16,54),(27,55),(21,56),(19,57),(23,58),(20,59),(22,60),(22,61),(23,62),(24,63),(15,64),(26,65),(17,66),(21,67),(21,68),(21,69),(22,70),(13,71),(33,72),(24,73),(16,74)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box89a : SpanBill boxPlan132 528 1963 20 choice89a 15835741165 1366303776518205959038557822 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice90a : ℕ := Box.sequence [(15,6),(21,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(22,31),(21,32),(21,33),(22,34),(21,35),(22,36),(22,37),(20,38),(22,39),(17,40),(26,41),(19,42),(22,43),(24,44),(21,45),(22,46),(19,47),(23,48),(13,49),(31,50),(21,51),(16,52),(27,53),(16,54),(27,55),(20,56),(20,57),(23,58),(20,59),(22,60),(22,61),(23,62),(23,63),(16,64),(26,65),(16,66),(22,67),(21,68),(20,69),(23,70),(13,71),(33,72),(23,73),(9,74)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box90a : SpanBill boxPlan132 528 1985 22 choice90a 15844763261 2127175118678889710003881064 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice91a : ℕ := Box.sequence [(6,4),(22,5),(21,6),(21,7),(22,8),(21,9),(21,10),(22,11),(22,12),(21,13),(21,14),(22,15),(22,16),(21,17),(21,18),(22,19),(21,20),(21,21),(22,22),(21,23),(21,24),(21,25),(21,26),(21,27),(20,28),(21,29),(22,30),(21,31),(21,32),(21,33),(22,34),(22,35),(21,36),(22,37),(20,38),(22,39),(18,40),(25,41),(20,42),(22,43),(23,44),(22,45),(21,46),(20,47),(22,48),(14,49),(30,50),(21,51),(16,52),(27,53),(16,54),(27,55),(21,56),(19,57),(23,58),(20,59),(22,60),(22,61),(23,62),(24,63),(15,64),(26,65),(17,66),(21,67),(21,68),(21,69),(22,70),(13,71),(34,72),(19,73)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box91a : SpanBill boxPlan132 528 2007 22 choice91a 15836124396 3523793019315232092166356629 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice92a : ℕ := Box.sequence [(16,3),(21,4),(22,5),(21,6),(22,7),(21,8),(21,9),(22,10),(21,11),(22,12),(21,13),(22,14),(21,15),(22,16),(21,17),(22,18),(21,19),(21,20),(22,21),(21,22),(21,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(22,33),(21,34),(22,35),(22,36),(21,37),(20,38),(23,39),(17,40),(26,41),(19,42),(22,43),(23,44),(22,45),(21,46),(20,47),(23,48),(13,49),(30,50),(21,51),(16,52),(27,53),(17,54),(26,55),(21,56),(19,57),(24,58),(19,59),(22,60),(22,61),(23,62),(24,63),(16,64),(25,65),(17,66),(22,67),(20,68),(21,69),(23,70),(12,71),(34,72),(11,73)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box92a : SpanBill boxPlan132 528 2030 20 choice92a 15872020082 5622008606930760816064421195 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice93a : ℕ := Box.sequence [(8,1),(21,2),(21,3),(22,4),(21,5),(22,6),(21,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(21,19),(22,20),(21,21),(21,22),(21,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(22,32),(21,33),(22,34),(21,35),(22,36),(21,37),(21,38),(22,39),(17,40),(26,41),(19,42),(22,43),(24,44),(21,45),(22,46),(19,47),(23,48),(13,49),(31,50),(21,51),(16,52),(26,53),(17,54),(27,55),(20,56),(20,57),(23,58),(20,59),(22,60),(22,61),(23,62),(23,63),(16,64),(26,65),(16,66),(22,67),(20,68),(21,69),(23,70),(13,71),(32,72)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box93a : SpanBill boxPlan132 528 2052 20 choice93a 15868204502 9357317061215583198706847691 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice94a : ℕ := Box.sequence [(21,0),(21,1),(21,2),(21,3),(22,4),(22,5),(21,6),(21,7),(22,8),(21,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(22,16),(21,17),(21,18),(22,19),(21,20),(21,21),(22,22),(20,23),(22,24),(20,25),(21,26),(21,27),(21,28),(21,29),(22,30),(21,31),(21,32),(21,33),(22,34),(22,35),(21,36),(22,37),(20,38),(22,39),(17,40),(26,41),(20,42),(22,43),(23,44),(22,45),(21,46),(20,47),(22,48),(14,49),(30,50),(21,51),(16,52),(27,53),(16,54),(27,55),(20,56),(20,57),(23,58),(20,59),(22,60),(22,61),(23,62),(23,63),(16,64),(26,65),(17,66),(21,67),(21,68),(21,69),(22,70),(13,71),(20,72)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box94a : SpanBill boxPlan132 528 2074 20 choice94a 15868085427 15577542792179324768249335074 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP116 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice77a : ℕ := Box.sequence [(15,6),(22,7),(21,8),(22,9),(20,10),(22,11),(21,12),(20,13),(21,14),(21,15),(21,16),(21,17),(21,18),(21,19),(22,20),(21,21),(22,22),(22,23),(21,24),(22,25),(21,26),(22,27),(22,28),(21,29),(22,30),(19,31),(23,32),(13,33),(30,34),(22,35),(16,36),(26,37),(17,38),(26,39),(21,40),(20,41),(23,42),(19,43),(23,44),(21,45),(24,46),(23,47),(16,48),(26,49),(16,50),(21,51),(21,52),(21,53),(22,54),(14,55),(33,56),(23,57),(18,58),(22,59),(14,60),(26,61),(24,62),(20,63),(1,64)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box77a : SpanBill boxPlan116 464 1695 24 choice77a 15696417498 3861291901059918396915005 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice78a : ℕ := Box.sequence [(5,4),(22,5),(21,6),(21,7),(22,8),(21,9),(21,10),(21,11),(21,12),(21,13),(20,14),(21,15),(21,16),(21,17),(21,18),(22,19),(21,20),(22,21),(22,22),(21,23),(22,24),(21,25),(22,26),(22,27),(21,28),(22,29),(21,30),(20,31),(22,32),(14,33),(30,34),(21,35),(16,36),(27,37),(17,38),(26,39),(20,40),(20,41),(23,42),(20,43),(22,44),(22,45),(23,46),(24,47),(15,48),(26,49),(16,50),(22,51),(21,52),(20,53),(23,54),(13,55),(33,56),(24,57),(17,58),(23,59),(14,60),(25,61),(25,62),(10,63)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box78a : SpanBill boxPlan116 464 1717 24 choice78a 15693659045 6241889132268494817998715 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice79a : ℕ := Box.sequence [(16,3),(22,4),(21,5),(21,6),(22,7),(22,8),(21,9),(21,10),(21,11),(21,12),(20,13),(21,14),(21,15),(21,16),(21,17),(21,18),(21,19),(22,20),(22,21),(21,22),(22,23),(21,24),(22,25),(22,26),(21,27),(22,28),(21,29),(22,30),(19,31),(23,32),(14,33),(30,34),(21,35),(16,36),(26,37),(17,38),(27,39),(20,40),(20,41),(23,42),(20,43),(22,44),(21,45),(24,46),(23,47),(16,48),(26,49),(16,50),(22,51),(21,52),(20,53),(23,54),(13,55),(33,56),(23,57),(18,58),(22,59),(15,60),(25,61),(25,62)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box79a : SpanBill boxPlan116 464 1740 20 choice79a 15731011820 10162533719478900539361828 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice80a : ℕ := Box.sequence [(5,1),(21,2),(21,3),(22,4),(21,5),(22,6),(21,7),(22,8),(21,9),(21,10),(21,11),(21,12),(20,13),(21,14),(21,15),(21,16),(21,17),(21,18),(21,19),(22,20),(22,21),(22,22),(21,23),(22,24),(21,25),(22,26),(21,27),(22,28),(22,29),(21,30),(19,31),(23,32),(14,33),(30,34),(21,35),(16,36),(27,37),(16,38),(27,39),(20,40),(20,41),(23,42),(20,43),(22,44),(22,45),(23,46),(23,47),(16,48),(26,49),(16,50),(22,51),(21,52),(20,53),(23,54),(13,55),(33,56),(24,57),(17,58),(22,59),(15,60),(25,61),(16,62)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box80a : SpanBill boxPlan116 464 1762 24 choice80a 15725534063 16015484692447548849006212 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice81a : ℕ := Box.sequence [(16,0),(21,1),(22,2),(21,3),(22,4),(21,5),(21,6),(22,7),(21,8),(22,9),(20,10),(22,11),(21,12),(20,13),(21,14),(21,15),(21,16),(21,17),(21,18),(21,19),(22,20),(21,21),(22,22),(22,23),(21,24),(22,25),(21,26),(22,27),(22,28),(21,29),(22,30),(19,31),(23,32),(13,33),(30,34),(22,35),(16,36),(26,37),(17,38),(26,39),(21,40),(20,41),(23,42),(19,43),(22,44),(22,45),(24,46),(23,47),(16,48),(26,49),(16,50),(21,51),(21,52),(21,53),(23,54),(13,55),(33,56),(23,57),(18,58),(22,59),(14,60),(26,61),(5,62)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box81a : SpanBill boxPlan116 464 1784 24 choice81a 15735510155 25888084053747221683984924 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP108 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice72a : ℕ := Box.sequence [(1,6),(21,7),(21,8),(21,9),(20,10),(21,11),(20,12),(21,13),(21,14),(22,15),(21,16),(22,17),(22,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(22,25),(21,26),(22,27),(21,28),(22,29),(21,30),(16,31),(27,32),(17,33),(26,34),(20,35),(20,36),(23,37),(20,38),(22,39),(22,40),(23,41),(23,42),(16,43),(26,44),(16,45),(22,46),(21,47),(20,48),(23,49),(13,50),(33,51),(24,52),(17,53),(22,54),(15,55),(25,56),(25,57),(18,58),(27,59),(16,60),(2,61)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box72a : SpanBill boxPlan108 432 1584 24 choice72a 15615516706 346495888757956399498291 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice73a : ℕ := Box.sequence [(9,5),(21,6),(21,7),(21,8),(21,9),(21,10),(20,11),(21,12),(21,13),(21,14),(21,15),(22,16),(21,17),(22,18),(22,19),(22,20),(21,21),(22,22),(21,23),(22,24),(21,25),(22,26),(21,27),(22,28),(21,29),(21,30),(17,31),(26,32),(17,33),(26,34),(21,35),(20,36),(22,37),(20,38),(23,39),(21,40),(24,41),(23,42),(15,43),(27,44),(15,45),(22,46),(21,47),(20,48),(23,49),(14,50),(32,51),(24,52),(17,53),(23,54),(14,55),(25,56),(25,57),(19,58),(27,59),(10,60)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box73a : SpanBill boxPlan108 432 1606 26 choice73a 15632703403 533308650766881828521936 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice74a : ℕ := Box.sequence [(2,3),(21,4),(22,5),(21,6),(21,7),(21,8),(21,9),(21,10),(20,11),(20,12),(21,13),(22,14),(21,15),(21,16),(22,17),(22,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(22,25),(21,26),(22,27),(21,28),(22,29),(21,30),(16,31),(27,32),(17,33),(26,34),(20,35),(20,36),(23,37),(20,38),(22,39),(22,40),(23,41),(23,42),(16,43),(26,44),(16,45),(22,46),(21,47),(20,48),(23,49),(13,50),(33,51),(24,52),(17,53),(22,54),(15,55),(25,56),(25,57),(19,58),(23,59)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box74a : SpanBill boxPlan108 432 1628 24 choice74a 15625941538 895795729647265403341518 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice75a : ℕ := Box.sequence [(10,2),(21,3),(22,4),(21,5),(21,6),(21,7),(22,8),(20,9),(21,10),(20,11),(21,12),(21,13),(21,14),(21,15),(22,16),(21,17),(22,18),(22,19),(22,20),(21,21),(22,22),(21,23),(22,24),(21,25),(22,26),(21,27),(22,28),(21,29),(22,30),(16,31),(26,32),(17,33),(26,34),(21,35),(20,36),(23,37),(19,38),(23,39),(21,40),(24,41),(23,42),(15,43),(27,44),(16,45),(21,46),(21,47),(21,48),(22,49),(14,50),(32,51),(24,52),(18,53),(22,54),(14,55),(25,56),(25,57),(19,58),(16,59)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box75a : SpanBill boxPlan108 432 1650 24 choice75a 15661210307 1387044255868783011279156 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice76a : ℕ := Box.sequence [(1,0),(21,1),(22,2),(21,3),(22,4),(21,5),(22,6),(21,7),(21,8),(20,9),(21,10),(20,11),(21,12),(21,13),(21,14),(22,15),(21,16),(22,17),(22,18),(21,19),(22,20),(21,21),(22,22),(21,23),(22,24),(22,25),(21,26),(22,27),(21,28),(21,29),(22,30),(16,31),(26,32),(17,33),(27,34),(20,35),(20,36),(23,37),(20,38),(22,39),(21,40),(24,41),(23,42),(16,43),(26,44),(16,45),(21,46),(22,47),(20,48),(23,49),(13,50),(33,51),(23,52),(18,53),(22,54),(15,55),(25,56),(25,57),(19,58),(6,59)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box76a : SpanBill boxPlan108 432 1675 20 choice76a 15721249535 2317821111276508182861549 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP148 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice99a : ℕ := Box.sequence [(18,5),(21,6),(21,7),(22,8),(21,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(21,25),(21,26),(22,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(21,34),(22,35),(21,36),(21,37),(21,38),(21,39),(19,40),(24,41),(20,42),(23,43),(22,44),(23,45),(20,46),(20,47),(22,48),(17,49),(26,50),(20,51),(21,52),(24,53),(22,54),(21,55),(19,56),(23,57),(14,58),(30,59),(21,60),(16,61),(27,62),(16,63),(27,64),(20,65),(20,66),(23,67),(20,68),(22,69),(22,70),(23,71),(23,72),(16,73),(26,74),(17,75),(21,76),(21,77),(21,78),(20,79)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box99a : SpanBill boxPlan148 592 2186 18 choice99a 15944319592 180484206732840727041960260204 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice100a : ℕ := Box.sequence [(10,3),(21,4),(21,5),(22,6),(21,7),(21,8),(21,9),(22,10),(21,11),(22,12),(21,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(22,20),(21,21),(22,22),(21,23),(21,24),(22,25),(21,26),(21,27),(21,28),(21,29),(22,30),(21,31),(21,32),(21,33),(21,34),(21,35),(21,36),(21,37),(21,38),(22,39),(19,40),(23,41),(21,42),(23,43),(21,44),(23,45),(20,46),(20,47),(23,48),(17,49),(26,50),(19,51),(22,52),(23,53),(22,54),(22,55),(19,56),(23,57),(13,58),(30,59),(22,60),(15,61),(27,62),(17,63),(26,64),(21,65),(19,66),(24,67),(19,68),(22,69),(22,70),(23,71),(24,72),(16,73),(25,74),(17,75),(22,76),(20,77),(21,78),(8,79)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box100a : SpanBill boxPlan148 592 2208 20 choice100a 15917604062 300558623096632628545460123520 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice101a : ℕ := Box.sequence [(21,2),(22,3),(21,4),(21,5),(22,6),(21,7),(21,8),(21,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(22,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(22,33),(21,34),(21,35),(21,36),(21,37),(21,38),(21,39),(20,40),(23,41),(21,42),(23,43),(21,44),(23,45),(20,46),(20,47),(23,48),(17,49),(25,50),(20,51),(22,52),(23,53),(22,54),(21,55),(20,56),(23,57),(13,58),(30,59),(21,60),(16,61),(27,62),(16,63),(27,64),(21,65),(19,66),(23,67),(20,68),(22,69),(22,70),(23,71),(24,72),(16,73),(25,74),(17,75),(22,76),(20,77),(18,78)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box101a : SpanBill boxPlan148 592 2230 20 choice101a 15913074410 491606633531375403748618063475 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice102a : ℕ := Box.sequence [(11,0),(22,1),(21,2),(22,3),(21,4),(21,5),(21,6),(22,7),(21,8),(21,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(21,25),(22,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(21,34),(22,35),(21,36),(21,37),(21,38),(21,39),(19,40),(24,41),(21,42),(23,43),(21,44),(23,45),(20,46),(20,47),(22,48),(17,49),(26,50),(20,51),(22,52),(23,53),(22,54),(21,55),(20,56),(23,57),(13,58),(30,59),(21,60),(16,61),(27,62),(16,63),(27,64),(21,65),(19,66),(23,67),(20,68),(22,69),(22,70),(23,71),(24,72),(16,73),(25,74),(17,75),(22,76),(20,77),(8,78)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box102a : SpanBill boxPlan148 592 2253 20 choice102a 15920972943 805253086731532244719144346183 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP100 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice67a : ℕ := Box.sequence [(4,6),(21,7),(20,8),(22,9),(21,10),(21,11),(22,12),(21,13),(23,14),(22,15),(21,16),(22,17),(21,18),(21,19),(22,20),(21,21),(22,22),(22,23),(21,24),(21,25),(21,26),(22,27),(21,28),(20,29),(21,30),(22,31),(20,32),(22,33),(22,34),(24,35),(23,36),(15,37),(27,38),(15,39),(22,40),(21,41),(20,42),(23,43),(14,44),(32,45),(24,46),(17,47),(22,48),(15,49),(25,50),(25,51),(18,52),(27,53),(16,54),(45,55)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box67a : SpanBill boxPlan100 400 1472 28 choice67a 15504407051 29993769952969480432558 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice68a : ℕ := Box.sequence [(14,5),(20,6),(20,7),(21,8),(21,9),(21,10),(21,11),(22,12),(22,13),(22,14),(22,15),(22,16),(21,17),(21,18),(21,19),(22,20),(22,21),(21,22),(22,23),(21,24),(22,25),(21,26),(21,27),(22,28),(20,29),(20,30),(23,31),(19,32),(23,33),(21,34),(24,35),(23,36),(15,37),(27,38),(15,39),(22,40),(22,41),(19,42),(23,43),(14,44),(32,45),(25,46),(16,47),(23,48),(15,49),(24,50),(26,51),(18,52),(27,53),(15,54),(38,55)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box68a : SpanBill boxPlan100 400 1494 26 choice68a 15552030249 46506109590242867248904 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice69a : ℕ := Box.sequence [(7,3),(22,4),(20,5),(20,6),(21,7),(20,8),(22,9),(21,10),(21,11),(22,12),(21,13),(23,14),(22,15),(21,16),(22,17),(21,18),(21,19),(21,20),(22,21),(22,22),(21,23),(22,24),(21,25),(21,26),(22,27),(21,28),(20,29),(20,30),(23,31),(20,32),(22,33),(22,34),(24,35),(23,36),(15,37),(27,38),(15,39),(22,40),(21,41),(20,42),(23,43),(13,44),(33,45),(24,46),(17,47),(22,48),(15,49),(25,50),(25,51),(18,52),(27,53),(16,54),(25,55)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box69a : SpanBill boxPlan100 400 1517 22 choice69a 15574538808 78523685409935176236733 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice70a : ℕ := Box.sequence [(20,2),(21,3),(22,4),(20,5),(20,6),(21,7),(20,8),(22,9),(21,10),(21,11),(22,12),(21,13),(23,14),(22,15),(21,16),(22,17),(21,18),(21,19),(22,20),(21,21),(22,22),(22,23),(21,24),(21,25),(21,26),(22,27),(21,28),(20,29),(20,30),(23,31),(20,32),(22,33),(22,34),(24,35),(23,36),(15,37),(27,38),(15,39),(22,40),(21,41),(20,42),(23,43),(13,44),(33,45),(24,46),(17,47),(22,48),(15,49),(25,50),(25,51),(18,52),(27,53),(16,54),(13,55)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box70a : SpanBill boxPlan100 400 1539 26 choice70a 15547541464 128659113197458564504827 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice71a : ℕ := Box.sequence [(7,0),(22,1),(20,2),(22,3),(21,4),(21,5),(20,6),(20,7),(21,8),(21,9),(21,10),(21,11),(22,12),(22,13),(22,14),(22,15),(22,16),(21,17),(21,18),(21,19),(22,20),(22,21),(21,22),(22,23),(21,24),(22,25),(21,26),(21,27),(22,28),(20,29),(20,30),(23,31),(19,32),(23,33),(21,34),(24,35),(23,36),(15,37),(27,38),(15,39),(22,40),(22,41),(20,42),(22,43),(14,44),(32,45),(24,46),(17,47),(23,48),(15,49),(24,50),(26,51),(18,52),(27,53),(15,54),(6,55)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box71a : SpanBill boxPlan100 400 1561 24 choice71a 15604951410 199582758322070514505584 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP140 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice95a : ℕ := Box.sequence [(12,5),(21,6),(21,7),(22,8),(21,9),(22,10),(21,11),(22,12),(21,13),(21,14),(22,15),(22,16),(21,17),(22,18),(21,19),(22,20),(21,21),(21,22),(22,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(22,33),(21,34),(21,35),(21,36),(22,37),(21,38),(22,39),(21,40),(24,41),(19,42),(20,43),(23,44),(17,45),(26,46),(19,47),(22,48),(23,49),(22,50),(22,51),(19,52),(23,53),(13,54),(30,55),(22,56),(15,57),(27,58),(17,59),(26,60),(21,61),(19,62),(24,63),(19,64),(22,65),(22,66),(24,67),(23,68),(16,69),(25,70),(17,71),(22,72),(20,73),(21,74),(23,75),(12,76),(19,77)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box95a : SpanBill boxPlan140 560 2096 20 choice95a 15882872394 25252744206731104578581936549 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice96a : ℕ := Box.sequence [(2,3),(21,4),(22,5),(21,6),(21,7),(22,8),(21,9),(22,10),(21,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(22,21),(21,22),(22,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(22,34),(21,35),(21,36),(22,37),(21,38),(22,39),(21,40),(23,41),(20,42),(20,43),(23,44),(17,45),(25,46),(20,47),(22,48),(23,49),(22,50),(21,51),(20,52),(23,53),(13,54),(30,55),(21,56),(16,57),(27,58),(17,59),(26,60),(21,61),(19,62),(23,63),(20,64),(22,65),(22,66),(23,67),(24,68),(16,69),(25,70),(17,71),(22,72),(20,73),(21,74),(23,75),(12,76),(9,77)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box96a : SpanBill boxPlan140 560 2119 20 choice96a 15889819696 41326867530967033340050271801 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice97a : ℕ := Box.sequence [(14,2),(21,3),(21,4),(21,5),(22,6),(21,7),(21,8),(22,9),(21,10),(22,11),(21,12),(22,13),(21,14),(22,15),(21,16),(22,17),(21,18),(22,19),(21,20),(22,21),(21,22),(21,23),(22,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(21,34),(22,35),(21,36),(21,37),(22,38),(22,39),(21,40),(23,41),(20,42),(20,43),(22,44),(18,45),(25,46),(20,47),(22,48),(23,49),(22,50),(21,51),(20,52),(23,53),(13,54),(30,55),(21,56),(16,57),(27,58),(16,59),(27,60),(21,61),(19,62),(23,63),(20,64),(22,65),(22,66),(23,67),(24,68),(16,69),(25,70),(17,71),(21,72),(21,73),(21,74),(23,75),(10,76)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box97a : SpanBill boxPlan140 560 2141 20 choice97a 15891146885 67317834886719544990499411444 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice98a : ℕ := Box.sequence [(6,0),(21,1),(21,2),(22,3),(21,4),(21,5),(21,6),(21,7),(22,8),(21,9),(22,10),(21,11),(22,12),(21,13),(21,14),(22,15),(22,16),(21,17),(22,18),(21,19),(22,20),(21,21),(21,22),(22,23),(21,24),(21,25),(21,26),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(22,33),(21,34),(21,35),(21,36),(22,37),(21,38),(22,39),(21,40),(24,41),(19,42),(20,43),(23,44),(17,45),(26,46),(19,47),(22,48),(23,49),(22,50),(22,51),(19,52),(23,53),(13,54),(30,55),(22,56),(15,57),(27,58),(17,59),(26,60),(21,61),(19,62),(24,63),(19,64),(22,65),(22,66),(24,67),(23,68),(16,69),(25,70),(17,71),(22,72),(20,73),(21,74),(21,75)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box98a : SpanBill boxPlan140 560 2163 20 choice98a 15887912025 111587893323976999869843659251 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP92 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice62a : ℕ := Box.sequence [(5,6),(21,7),(22,8),(23,9),(23,10),(21,11),(21,12),(21,13),(21,14),(21,15),(22,16),(22,17),(22,18),(21,19),(22,20),(21,21),(21,22),(21,23),(21,24),(21,25),(22,26),(20,27),(21,28),(24,29),(23,30),(15,31),(27,32),(15,33),(22,34),(22,35),(19,36),(23,37),(14,38),(32,39),(25,40),(16,41),(23,42),(15,43),(24,44),(26,45),(17,46),(28,47),(16,48),(68,49),(23,50)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box62a : SpanBill boxPlan92 368 1361 26 choice62a 15456819702 2586588669313309921847 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice63a : ℕ := Box.sequence [(16,5),(21,6),(21,7),(23,8),(22,9),(23,10),(21,11),(21,12),(21,13),(21,14),(21,15),(22,16),(22,17),(22,18),(21,19),(22,20),(21,21),(21,22),(21,23),(21,24),(22,25),(21,26),(21,27),(21,28),(24,29),(23,30),(15,31),(27,32),(15,33),(21,34),(22,35),(20,36),(23,37),(14,38),(32,39),(24,40),(17,41),(22,42),(15,43),(24,44),(26,45),(17,46),(28,47),(16,48),(68,49),(21,50)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box63a : SpanBill boxPlan92 368 1391 24 choice63a 15601334262 4239883798720508011812 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice64a : ℕ := Box.sequence [(9,3),(21,4),(20,5),(21,6),(21,7),(23,8),(22,9),(23,10),(21,11),(21,12),(21,13),(21,14),(21,15),(22,16),(22,17),(22,18),(21,19),(22,20),(21,21),(21,22),(21,23),(21,24),(22,25),(21,26),(20,27),(22,28),(24,29),(23,30),(15,31),(27,32),(15,33),(21,34),(22,35),(20,36),(22,37),(15,38),(32,39),(24,40),(17,41),(22,42),(15,43),(24,44),(26,45),(17,46),(28,47),(16,48),(68,49),(1,50)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box64a : SpanBill boxPlan92 368 1405 28 choice64a 15451350001 6736752371805506311641 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice65a : ℕ := Box.sequence [(20,2),(22,3),(21,4),(19,5),(21,6),(21,7),(23,8),(23,9),(22,10),(22,11),(20,12),(21,13),(21,14),(22,15),(21,16),(23,17),(21,18),(22,19),(21,20),(21,21),(22,22),(21,23),(21,24),(21,25),(21,26),(21,27),(21,28),(24,29),(23,30),(15,31),(27,32),(15,33),(22,34),(22,35),(19,36),(23,37),(14,38),(32,39),(25,40),(16,41),(23,42),(15,43),(24,44),(26,45),(17,46),(28,47),(15,48),(60,49)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box65a : SpanBill boxPlan92 368 1428 28 choice65a 15491479390 10762917088596403787165 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice66a : ℕ := Box.sequence [(12,0),(20,1),(20,2),(22,3),(21,4),(20,5),(21,6),(21,7),(22,8),(23,9),(23,10),(21,11),(21,12),(21,13),(21,14),(21,15),(22,16),(22,17),(22,18),(21,19),(22,20),(21,21),(21,22),(21,23),(21,24),(21,25),(22,26),(20,27),(22,28),(23,29),(23,30),(16,31),(26,32),(16,33),(21,34),(22,35),(20,36),(22,37),(14,38),(33,39),(24,40),(17,41),(22,42),(15,43),(24,44),(26,45),(18,46),(27,47),(16,48),(54,49)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box66a : SpanBill boxPlan92 368 1455 24 choice66a 15616437699 17499103363845494865778 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide57AP84 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice57a : ℕ := Box.sequence [(17,7),(20,8),(20,9),(20,10),(21,11),(24,12),(21,13),(22,14),(21,15),(21,16),(22,17),(21,18),(22,19),(20,20),(22,21),(20,22),(22,23),(20,24),(26,25),(14,26),(28,27),(14,28),(22,29),(22,30),(19,31),(23,32),(15,33),(31,34),(25,35),(16,36),(23,37),(16,38),(23,39),(26,40),(16,41),(29,42),(16,43),(68,44),(78,45),(5,46)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box57a : SpanBill boxPlan84 336 1267 28 choice57a 15636661167 232810493305788215884 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice58a : ℕ := Box.sequence [(7,5),(23,6),(22,7),(20,8),(20,9),(20,10),(22,11),(23,12),(21,13),(22,14),(22,15),(20,16),(22,17),(21,18),(22,19),(20,20),(22,21),(21,22),(21,23),(21,24),(25,25),(15,26),(27,27),(15,28),(21,29),(23,30),(19,31),(22,32),(15,33),(32,34),(25,35),(16,36),(22,37),(16,38),(23,39),(27,40),(16,41),(28,42),(17,43),(68,44),(51,45)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box58a : SpanBill boxPlan84 336 1271 26 choice58a 15348580504 366670836766692938289 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice59a : ℕ := Box.sequence [(19,4),(24,5),(24,6),(22,7),(20,8),(20,9),(20,10),(22,11),(23,12),(21,13),(22,14),(22,15),(20,16),(22,17),(21,18),(22,19),(20,20),(22,21),(21,22),(21,23),(21,24),(25,25),(15,26),(27,27),(15,28),(21,29),(23,30),(19,31),(22,32),(15,33),(32,34),(25,35),(16,36),(22,37),(16,38),(23,39),(26,40),(17,41),(28,42),(16,43),(69,44),(40,45)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box59a : SpanBill boxPlan84 336 1297 26 choice59a 15393724234 628829314973193403082 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice60a : ℕ := Box.sequence [(5,2),(18,3),(22,4),(24,5),(24,6),(22,7),(20,8),(20,9),(20,10),(22,11),(23,12),(21,13),(22,14),(22,15),(21,16),(21,17),(21,18),(22,19),(20,20),(22,21),(21,22),(21,23),(21,24),(25,25),(15,26),(27,27),(15,28),(22,29),(22,30),(19,31),(23,32),(14,33),(32,34),(25,35),(16,36),(22,37),(16,38),(23,39),(27,40),(16,41),(28,42),(17,43),(68,44),(46,45)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box60a : SpanBill boxPlan84 336 1329 26 choice60a 15634636765 953762641808848375992 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
def choice61a : ℕ := Box.sequence [(1,0),(21,1),(20,2),(18,3),(22,4),(24,5),(24,6),(22,7),(20,8),(20,9),(20,10),(22,11),(23,12),(21,13),(22,14),(22,15),(20,16),(22,17),(21,18),(22,19),(20,20),(22,21),(21,22),(21,23),(21,24),(25,25),(15,26),(27,27),(15,28),(22,29),(22,30),(19,31),(23,32),(14,33),(32,34),(25,35),(16,36),(22,37),(16,38),(23,39),(27,40),(16,41),(28,42),(16,43),(69,44),(18,45)]
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem box61a : SpanBill boxPlan84 336 1338 26 choice61a 15427886185 1583179569761432746888 := by
  apply SpanMemo.full
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end
