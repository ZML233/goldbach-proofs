import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices84
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series84

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock172 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case169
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
  ⟨sheet169a,
    ⟨1150,63639825,1225325000,138514000,271990000,842340000,
      #[1002937185766, 1341944292570, 1454015173196, 1788492305244],#[1048628509055, 1900624020773, 2214070407004, 3362115171202]⟩,
    190,928,191,85403,950241233,specticket169,448466529249,771658947641⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999645, 41574812, 15083984764, 95896575358213388053, 16034465, 271656949476240000, 48000, 324, 60, 690, 8606155, 4849986428, 23521268495, 685814720, 9107353600, 71, 55⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3457)
  · exact (by decide : 700 ≤ 1176)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet169a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer169.1,spectral169,
    certified169a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1204/64 := by rw [hy]; norm_num [band,Band.y,data,sheet169a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet169a]
    have h₃ : c.hi ≤ 31.525500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet169a])
    have h₄ := c.wide_T5_169a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short169_mass g N
    norm_num [data,band,sheet169a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short169_spacing g N
  norm_num [data,band,sheet169a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case169
end
noncomputable section
namespace Second.Frames.Window.Deep.Case170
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
  ⟨sheet170a,
    ⟨1164,79201041,1237431000,136498000,270790000,840790000,
      #[1000654522497, 1338154805335, 1449734953314, 1782734835865],#[1043686359472, 1889621171974, 2200798209964, 3340157291918]⟩,
    190,1295,191,83482,1508915002,specticket170,448466529249,735200780557⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999739, 53694954, 15169108211, 151141980506652877153, 15927853, 284289584874336000, 48000, 330, 59, 690, 8606155, 7625008459, 23016254413, 686003743, 9994652670, 71, 56⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3521)
  · exact (by decide : 700 ≤ 1201)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet170a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer170.1,spectral170,
    certified170a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1229/64 := by rw [hy]; norm_num [band,Band.y,data,sheet170a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet170a]
    have h₃ : c.hi ≤ 32.134875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet170a])
    have h₄ := c.wide_T5_170a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short170_mass g N
    norm_num [data,band,sheet170a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short170_spacing g N
  norm_num [data,band,sheet170a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case170
end
noncomputable section
namespace Second.Frames.Window.Deep.Case171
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
  ⟨sheet171a,
    ⟨1184,108254988,1254475000,133683000,271550000,842970000,
      #[1003285196279, 1341733633212, 1453626634761, 1787561245790],#[1049195634202, 1899765641955, 2212651027678, 3358296199716]⟩,
    190,1295,191,81601,2451154157,specticket171,448466529249,735200780557⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999808, 68369558, 15207950666, 236041463173618372790, 14369539, 636999125269344000, 48000, 336, 57, 690, 8606155, 11902292673, 22798970081, 686186134, 10366288940, 71, 57⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3585)
  · exact (by decide : 700 ≤ 1223)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet171a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer171.1,spectral171,
    certified171a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1251/64 := by rw [hy]; norm_num [band,Band.y,data,sheet171a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet171a]
    have h₃ : c.hi ≤ 32.791125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet171a])
    have h₄ := c.wide_T5_171a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short171_mass g N
    norm_num [data,band,sheet171a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short171_spacing g N
  norm_num [data,band,sheet171a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case171
end
noncomputable section
namespace Second.Frames.Window.Deep.Case172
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
  ⟨sheet172a,
    ⟨1200,139002156,1267903000,131491000,271190000,842290000,
      #[1002387801997, 1340385299253, 1452130710165, 1785622299813],#[1047284397141, 1895892046362, 2208047569142, 3350944800715]⟩,
    190,1808,191,79892,3907913592,specticket172,448466529249,702897319377⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan84,140145790390, 140145790403, 999857, 85879265, 15266887349, 370068654703676347199, 14369539, 636999125269344000, 48000, 341, 57, 690, 8606155, 18621161957, 22481726923, 686362235, 10635886370, 71, 58⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3649)
  · exact (by decide : 700 ≤ 1247)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet172a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner84.1,center_outer172.1,spectral172,
    certified172a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1273/64 := by rw [hy]; norm_num [band,Band.y,data,sheet172a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet172a]
    have h₃ : c.hi ≤ 33.384875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet172a])
    have h₄ := c.wide_T5_172a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short172_mass g N
    norm_num [data,band,sheet172a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short172_spacing g N
  norm_num [data,band,sheet172a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case172
end
end

/- LoghatMidClosed172 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case169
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower169,
    by decide +kernel,SquareSum.centered84,⟨_,box169a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet169a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3456 ≤ 64*log N) (hu : 64*log N ≤ 3520) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((55:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet169a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet169a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3457:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3520:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case169
end
noncomputable section
namespace Second.Frames.Window.Deep.Case170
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower170,
    by decide +kernel,SquareSum.centered84,⟨_,box170a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet170a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3520 ≤ 64*log N) (hu : 64*log N ≤ 3584) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((56:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet170a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet170a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3521:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3584:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case170
end
noncomputable section
namespace Second.Frames.Window.Deep.Case171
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower171,
    by decide +kernel,SquareSum.centered84,⟨_,box171a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet171a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3584 ≤ 64*log N) (hu : 64*log N ≤ 3648) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((57:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet171a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet171a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3585:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3648:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case171
end
noncomputable section
namespace Second.Frames.Window.Deep.Case172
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm84,center_upper84⟩,center_lower172,
    by decide +kernel,SquareSum.centered84,⟨_,box172a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet172a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3648 ≤ 64*log N) (hu : 64*log N ≤ 3712) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((58:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet172a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet172a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3649:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3712:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case172
end
end
