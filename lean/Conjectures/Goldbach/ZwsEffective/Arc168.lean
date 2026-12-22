import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices76
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series76

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock168 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case165
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def data : BlockData :=
  ⟨sheet165a,
    ⟨1050,13339632,1213032000,153652000,266700000,829790000,
      #[987221089346, 1319615044268, 1429512791580, 1757481824891],#[1015717850196, 1837404600272, 2139631441318, 3245931459162]⟩,
    115,665,127,83513,217246390,specticket165,485581317579,746010613739⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999818, 5973241, 15171298449, 20680138037769922865, 28651436, 83655663396432000, 48000, 283, 49, 690, 13912602, 1044162927, 23009965329, 685095333, 9437852460, 71, 52⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3265)
  · exact (by decide : 700 ≤ 1114)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet165a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer165.1,spectral165,
    certified165a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1144/64 := by rw [hy]; norm_num [band,Band.y,data,sheet165a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [band,Band.h,data,sheet165a]
    have h₃ : c.hi ≤ 29.525500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet165a])
    have h₄ := c.wide_T5_165a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short165_mass g N
    norm_num [data,band,sheet165a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short165_spacing g N
  norm_num [data,band,sheet165a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case165
end
noncomputable section
namespace Second.Frames.Window.Deep.Case166
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def data : BlockData :=
  ⟨sheet166a,
    ⟨1060,15595610,1222515000,152236000,267130000,830600000,
      #[988290762976, 1321223350211, 1431297385650, 1759795587172],#[1017961837337, 1841954066192, 2145038382409, 3254566797776]⟩,
    115,665,127,82576,275518555,specticket166,485581317579,746010613739⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999848, 6663062, 15191090500, 25828414588032930534, 25977302, 147249197464176000, 48000, 283, 48, 690, 13912602, 1305446252, 22899751165, 685204031, 9714098250, 71, 52⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3297)
  · exact (by decide : 700 ≤ 1125)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet166a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer166.1,spectral166,
    certified166a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1155/64 := by rw [hy]; norm_num [band,Band.y,data,sheet166a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [band,Band.h,data,sheet166a]
    have h₃ : c.hi ≤ 29.853625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet166a])
    have h₄ := c.wide_T5_166a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short166_mass g N
    norm_num [data,band,sheet166a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short166_spacing g N
  norm_num [data,band,sheet166a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case166
end
noncomputable section
namespace Second.Frames.Window.Deep.Case167
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def data : BlockData :=
  ⟨sheet167a,
    ⟨1068,17672141,1230037000,151074000,263920000,823280000,
      #[979046438304, 1307964625130, 1416720466599, 1741269284268],#[998799034527, 1804831564228, 2101262596363, 3185988231714]⟩,
    115,665,127,82576,281963666,specticket167,485581317579,746010613739⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999872, 7411749, 15453642057, 36216922161521682723, 25977302, 147249197464176000, 48000, 289, 48, 690, 13912602, 1825620317, 21767483339, 685415276, 7927198660, 71, 53⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3329)
  · exact (by decide : 700 ≤ 1153)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet167a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer167.1,spectral167,
    certified167a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1183/64 := by rw [hy]; norm_num [band,Band.y,data,sheet167a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [band,Band.h,data,sheet167a]
    have h₃ : c.hi ≤ 30.416125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet167a])
    have h₄ := c.wide_T5_167a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short167_mass g N
    norm_num [data,band,sheet167a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short167_spacing g N
  norm_num [data,band,sheet167a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case167
end
noncomputable section
namespace Second.Frames.Window.Deep.Case168
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def data : BlockData :=
  ⟨sheet168a,
    ⟨1106,32000114,1265015000,145364000,270940000,840080000,
      #[1000046154917, 1337739440863, 1449379382680, 1782564574275],#[1042511970682, 1888601943663, 2199857541296, 3339706960241]⟩,
    115,928,127,80712,510393543,specticket168,485581317579,712678180740⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999925, 10047978, 15327936652, 54545268543628338344, 23939867, 250893197220576000, 48000, 294, 47, 690, 13912602, 2749856066, 22324765955, 685618697, 8789514500, 71, 54⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3393)
  · exact (by decide : 700 ≤ 1166)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet168a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer168.1,spectral168,
    certified168a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1194/64 := by rw [hy]; norm_num [band,Band.y,data,sheet168a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet168a]
    have h₃ : c.hi ≤ 31.181750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet168a])
    have h₄ := c.wide_T5_168a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short168_mass g N
    norm_num [data,band,sheet168a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short168_spacing g N
  norm_num [data,band,sheet168a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case168
end
end

/- LoghatMidClosed168 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case165
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Solution data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower165,
    by decide +kernel,SquareSum.centered76,⟨_,box165a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet165a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3264 ≤ 64*log N) (hu : 64*log N ≤ 3296) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((52:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet165a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet165a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3265:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3296:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case165
end
noncomputable section
namespace Second.Frames.Window.Deep.Case166
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Solution data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower166,
    by decide +kernel,SquareSum.centered76,⟨_,box166a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet166a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3296 ≤ 64*log N) (hu : 64*log N ≤ 3328) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((52:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet166a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet166a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3297:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3328:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case166
end
noncomputable section
namespace Second.Frames.Window.Deep.Case167
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Solution data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower167,
    by decide +kernel,SquareSum.centered76,⟨_,box167a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet167a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3328 ≤ 64*log N) (hu : 64*log N ≤ 3392) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((53:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet167a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet167a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3329:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3392:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case167
end
noncomputable section
namespace Second.Frames.Window.Deep.Case168
open Real Finset
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam
open Second.Early
open ChenLoghat.Dyn ChenLoghat.Wide.Allowance ChenLoghat.WindowWide
open BlockData
open Bounds (Band)
open scoped Classical
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Solution data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower168,
    by decide +kernel,SquareSum.centered76,⟨_,box168a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet168a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3392 ≤ 64*log N) (hu : 64*log N ≤ 3456) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((54:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet168a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet168a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3393:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3456:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case168
end
end
