import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices84
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series84

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock176 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case173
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
  ⟨sheet173a,
    ⟨1194,126562904,1262889000,132307000,263980000,824530000,
      #[980320146412, 1309307652002, 1418090016740, 1742711834992],#[1001316643961, 1808404626427, 2105204984788, 3191104063165]⟩,
    190,1808,191,78122,5691506748,specticket173,448466529249,702897319377⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999893, 106571541, 15512252302, 601247763157189051328, 13751754, 931364645227728000, 48000, 347, 56, 690, 8606155, 30215527932, 21287491162, 686532367, 10370885580, 71, 59⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3713)
  · exact (by decide : 700 ≤ 1282)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet173a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer173.1,spectral173,
    certified173a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1308/64 := by rw [hy]; norm_num [band,Band.y,data,sheet173a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet173a]
    have h₃ : c.hi ≤ 33.838000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet173a])
    have h₄ := c.wide_T5_173a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short173_mass g N
    norm_num [data,band,sheet173a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short173_spacing g N
  norm_num [data,band,sheet173a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case173
end
noncomputable section
namespace Second.Frames.Window.Deep.Case174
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
  ⟨sheet174a,
    ⟨1214,172990978,1279507000,129619000,264850000,825620000,
      #[981941516084, 1312021625457, 1421159748851, 1746852621986],#[1004758602243, 1816116840933, 2114516462965, 3206540018939]⟩,
    190,2523,191,76580,9200715742,specticket174,448466529249,673982484371⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999920, 131655301, 15560121678, 937453632879983603119, 12939884, 1708753605191328000, 48000, 353, 54, 690, 8606155, 47089774626, 21105591637, 686696827, 9858005530, 71, 60⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3777)
  · exact (by decide : 700 ≤ 1304)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet174a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer174.1,spectral174,
    certified174a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1330/64 := by rw [hy]; norm_num [band,Band.y,data,sheet174a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet174a]
    have h₃ : c.hi ≤ 34.494250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet174a])
    have h₄ := c.wide_T5_174a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short174_mass g N
    norm_num [data,band,sheet174a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short174_spacing g N
  norm_num [data,band,sheet174a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case174
end
noncomputable section
namespace Second.Frames.Window.Deep.Case175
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
  ⟨sheet175a,
    ⟨1216,178482301,1281154000,129356000,260390000,816880000,
      #[970512422811, 1295007577329, 1402316549277, 1722521019255],#[981106994791, 1768670357573, 2058228509226, 3117042352674]⟩,
    190,2523,191,75738,11350761501,specticket175,448466529249,673982484371⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999941, 162983148, 15739757245, 1506759989407308091881, 12554690, 2342420279572080000, 48000, 359, 53, 690, 8606155, 75618103633, 20318804757, 686855896, 8778355680, 71, 61⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3841)
  · exact (by decide : 700 ≤ 1335)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet175a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer175.1,spectral175,
    certified175a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1361/64 := by rw [hy]; norm_num [band,Band.y,data,sheet175a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet175a]
    have h₃ : c.hi ≤ 35.009875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet175a])
    have h₄ := c.wide_T5_175a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short175_mass g N
    norm_num [data,band,sheet175a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short175_spacing g N
  norm_num [data,band,sheet175a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case175
end
noncomputable section
namespace Second.Frames.Window.Deep.Case176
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
  ⟨sheet176a,
    ⟨1210,162509985,1276205000,130150000,253800000,800500000,
      #[950197586552, 1266458364789, 1371058692030, 1683156123891],#[940142274762, 1691021955111, 1967020139335, 2975560743574]⟩,
    190,2523,191,74235,17318211957,specticket176,448466529249,673982484371⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999956, 201202571, 15973834670, 2450331499468702811078, 12001034, 3847994995317024000, 48000, 365, 51, 690, 8606155, 122910177295, 19307827333, 687009833, 7220941470, 71, 62⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3905)
  · exact (by decide : 700 ≤ 1370)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet176a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer176.1,spectral176,
    certified176a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1396/64 := by rw [hy]; norm_num [band,Band.y,data,sheet176a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet176a]
    have h₃ : c.hi ≤ 35.463000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet176a])
    have h₄ := c.wide_T5_176a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short176_mass g N
    norm_num [data,band,sheet176a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short176_spacing g N
  norm_num [data,band,sheet176a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case176
end
end

/- LoghatMidClosed176 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case173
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower173,
    by decide +kernel,SquareSum.centered84,⟨_,box173a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet173a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3712 ≤ 64*log N) (hu : 64*log N ≤ 3776) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((59:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet173a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet173a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3713:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3776:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case173
end
noncomputable section
namespace Second.Frames.Window.Deep.Case174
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower174,
    by decide +kernel,SquareSum.centered84,⟨_,box174a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet174a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3776 ≤ 64*log N) (hu : 64*log N ≤ 3840) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((60:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet174a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet174a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3777:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3840:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case174
end
noncomputable section
namespace Second.Frames.Window.Deep.Case175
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower175,
    by decide +kernel,SquareSum.centered84,⟨_,box175a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet175a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3840 ≤ 64*log N) (hu : 64*log N ≤ 3904) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((61:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet175a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet175a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3841:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3904:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case175
end
noncomputable section
namespace Second.Frames.Window.Deep.Case176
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower176,
    by decide +kernel,SquareSum.centered84,⟨_,box176a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet176a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3904 ≤ 64*log N) (hu : 64*log N ≤ 3968) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((62:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet176a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet176a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3905:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3968:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case176
end
end
