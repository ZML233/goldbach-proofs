import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices76
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series76

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock164 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case160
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
  ⟨sheet160a,
    ⟨1010,7140191,1171267000,159760000,266380000,827960000,
      #[985211441734, 1317210863992, 1426975327611, 1754551454245],#[1011652450701, 1830822791825, 2132139025825, 3235247020120]⟩,
    115,476,127,87665,82079375,specticket160,485581317579,786333433221⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999635, 3782400, 15001701874, 8092373510510828003, 28651436, 83655663396432000, 48000, 273, 49, 690, 13912602, 412583859, 23963936469, 684578876, 8204969810, 71, 50⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3137)
  · exact (by decide : 700 ≤ 1062)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet160a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer160.1,spectral160,
    certified160a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1094/64 := by rw [hy]; norm_num [band,Band.y,data,sheet160a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet160a]
    have h₃ : c.hi ≤ 28.119250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet160a])
    have h₄ := c.wide_T5_160a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short160_mass g N
    norm_num [data,band,sheet160a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short160_spacing g N
  norm_num [data,band,sheet160a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case160
end
noncomputable section
namespace Second.Frames.Window.Deep.Case161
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
  ⟨sheet161a,
    ⟨1016,7841966,1177510000,158742000,266960000,830490000,
      #[988075771847, 1320794330461, 1430799029067, 1759087871588],#[1017485920032, 1840704121758, 2143496207571, 3251883784513]⟩,
    115,476,127,87665,84859105,specticket161,485581317579,786333433221⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999693, 4262419, 15001721778, 9007742733919297724, 28651436, 83655663396432000, 48000, 273, 49, 690, 13912602, 458832339, 23934099941, 684638578, 8560339890, 71, 50⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3153)
  · exact (by decide : 700 ≤ 1067)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet161a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer161.1,spectral161,
    certified161a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1099/64 := by rw [hy]; norm_num [band,Band.y,data,sheet161a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet161a]
    have h₃ : c.hi ≤ 28.291125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet161a])
    have h₄ := c.wide_T5_161a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short161_mass g N
    norm_num [data,band,sheet161a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short161_spacing g N
  norm_num [data,band,sheet161a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case161
end
noncomputable section
namespace Second.Frames.Window.Deep.Case162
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
  ⟨sheet162a,
    ⟨1026,9168186,1188005000,157122000,267390000,831210000,
      #[989056444610, 1322314098469, 1432494931382, 1761313007347],#[1019555485236, 1845022200737, 2148652441932, 3260213106854]⟩,
    115,476,127,86729,105873439,specticket162,485581317579,786333433221⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999693, 4262419, 15079013327, 10593677982038887515, 28651436, 83655663396432000, 48000, 273, 49, 690, 13912602, 538129102, 23630232469, 684756192, 7734437160, 71, 50⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3169)
  · exact (by decide : 700 ≤ 1078)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet162a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer162.1,spectral162,
    certified162a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1110/64 := by rw [hy]; norm_num [band,Band.y,data,sheet162a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet162a]
    have h₃ : c.hi ≤ 28.619250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet162a])
    have h₄ := c.wide_T5_162a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short162_mass g N
    norm_num [data,band,sheet162a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short162_spacing g N
  norm_num [data,band,sheet162a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case162
end
noncomputable section
namespace Second.Frames.Window.Deep.Case163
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
  ⟨sheet163a,
    ⟨1040,11409992,1202821000,155027000,269230000,836630000,
      #[995565964419, 1331118417608, 1442056929784, 1773137930593],#[1033044036186, 1869712234275, 2177468138214, 3304183779934]⟩,
    115,476,127,86729,114537169,specticket163,485581317579,786333433221⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999742, 4779822, 15060481530, 13106819383983025109, 28651436, 83655663396432000, 48000, 278, 49, 690, 13912602, 664303575, 23669611886, 684871478, 8311232840, 71, 51⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3201)
  · exact (by decide : 700 ≤ 1087)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet163a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer163.1,spectral163,
    certified163a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1119/64 := by rw [hy]; norm_num [band,Band.y,data,sheet163a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet163a]
    have h₃ : c.hi ≤ 28.978625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet163a])
    have h₄ := c.wide_T5_163a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short163_mass g N
    norm_num [data,band,sheet163a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short163_spacing g N
  norm_num [data,band,sheet163a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case163
end
noncomputable section
namespace Second.Frames.Window.Deep.Case164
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
  ⟨sheet164a,
    ⟨1052,13763078,1214935000,153372000,270660000,838590000,
      #[998397768664, 1335745269982, 1447268771055, 1780110083321],#[1039127913784, 1883056709468, 2193528627848, 3330615315301]⟩,
    115,665,127,84514,186293567,specticket164,485581317579,746010613739⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan76,151744161743, 151744161752, 999783, 5347886, 15043153971, 16246796037662049703, 28651436, 83655663396432000, 48000, 278, 49, 690, 13912602, 821870472, 23709705789, 684984502, 8817671760, 71, 51⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut 76 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3233)
  · exact (by decide : 700 ≤ 1097)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet164a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner76.1,center_outer164.1,spectral164,
    certified164a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1127/64 := by rw [hy]; norm_num [band,Band.y,data,sheet164a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [band,Band.h,data,sheet164a]
    have h₃ : c.hi ≤ 29.291125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet164a])
    have h₄ := c.wide_T5_164a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short164_mass g N
    norm_num [data,band,sheet164a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short164_spacing g N
  norm_num [data,band,sheet164a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case164
end
end

/- LoghatMidClosed164 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case160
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower160,
    by decide +kernel,SquareSum.centered76,⟨_,box160a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet160a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3136 ≤ 64*log N) (hu : 64*log N ≤ 3152) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((50:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet160a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet160a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3137:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3152:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case160
end
noncomputable section
namespace Second.Frames.Window.Deep.Case161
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower161,
    by decide +kernel,SquareSum.centered76,⟨_,box161a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet161a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3152 ≤ 64*log N) (hu : 64*log N ≤ 3168) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((50:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet161a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet161a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3153:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3168:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case161
end
noncomputable section
namespace Second.Frames.Window.Deep.Case162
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower162,
    by decide +kernel,SquareSum.centered76,⟨_,box162a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet162a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3168 ≤ 64*log N) (hu : 64*log N ≤ 3200) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((50:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet162a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet162a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3169:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3200:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case162
end
noncomputable section
namespace Second.Frames.Window.Deep.Case163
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower163,
    by decide +kernel,SquareSum.centered76,⟨_,box163a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet163a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3200 ≤ 64*log N) (hu : 64*log N ≤ 3232) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((51:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet163a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet163a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3201:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3232:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case163
end
noncomputable section
namespace Second.Frames.Window.Deep.Case164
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm76,center_upper76⟩,center_lower164,
    by decide +kernel,SquareSum.centered76,⟨_,box164a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet164a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3232 ≤ 64*log N) (hu : 64*log N ≤ 3264) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((51:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet164a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet164a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3233:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3264:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case164
end
end
