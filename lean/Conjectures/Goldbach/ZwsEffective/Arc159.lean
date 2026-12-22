import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices69
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series69

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock159 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case154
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
  ⟨sheet154a,
    ⟨974,4068358,1227544000,167273000,270220000,837130000,
      #[996679054997, 1333478643432, 1444820679430, 1777120975770],#[1035561087528, 1876684040216, 2186125486726, 3319454781534]⟩,
    74,341,79,83050,35916038,specticket154,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999929, 611380, 15082856793, 3540461938011540225, 53723509, 43732501227600000, 48000, 239, 44, 690, 23899237, 179821102, 23498367319, 684207531, 7877311710, 71, 48⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3041)
  · exact (by decide : 700 ≤ 1032)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet154a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer154.1,spectral154,
    certified154a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1066/64 := by rw [hy]; norm_num [band,Band.y,data,sheet154a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet154a]
    have h₃ : c.hi ≤ 27.556750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet154a])
    have h₄ := c.wide_T5_154a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short154_mass g N
    norm_num [data,band,sheet154a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short154_spacing g N
  norm_num [data,band,sheet154a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case154
end
noncomputable section
namespace Second.Frames.Window.Deep.Case155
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
  ⟨sheet155a,
    ⟨980,4468217,1233686000,166093000,271250000,839960000,
      #[1000121235737, 1338206464303, 1449972283200, 1783539470536],#[1042755402442, 1890062402119, 2201785518078, 3343533800563]⟩,
    74,341,79,83050,37264864,specticket155,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999942, 660913, 15074912709, 3921754064386001014, 44769591, 76095048466080000, 48000, 239, 43, 690, 23899237, 200553369, 23592269464, 684271034, 7796190360, 71, 48⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3057)
  · exact (by decide : 700 ≤ 1037)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet155a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer155.1,spectral155,
    certified155a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1069/64 := by rw [hy]; norm_num [band,Band.y,data,sheet155a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet155a]
    have h₃ : c.hi ≤ 27.697375 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet155a])
    have h₄ := c.wide_T5_155a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short155_mass g N
    norm_num [data,band,sheet155a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short155_spacing g N
  norm_num [data,band,sheet155a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case155
end
noncomputable section
namespace Second.Frames.Window.Deep.Case156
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
  ⟨sheet156a,
    ⟨978,4330745,1231634000,166485000,268840000,834010000,
      #[992731378238, 1327805002216, 1438580402583, 1769182826435],#[1027281785803, 1860598188178, 2167146695467, 3289682723259]⟩,
    74,341,79,82213,43511374,specticket156,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999942, 660913, 15158438830, 4423411944142121908, 44769591, 76095048466080000, 48000, 244, 43, 690, 23899237, 225636263, 23177641837, 684333878, 7761160580, 71, 49⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3073)
  · exact (by decide : 700 ≤ 1046)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet156a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer156.1,spectral156,
    certified156a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1078/64 := by rw [hy]; norm_num [band,Band.y,data,sheet156a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet156a]
    have h₃ : c.hi ≤ 27.806750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet156a])
    have h₄ := c.wide_T5_156a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short156_mass g N
    norm_num [data,band,sheet156a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short156_spacing g N
  norm_num [data,band,sheet156a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case156
end
noncomputable section
namespace Second.Frames.Window.Deep.Case157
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
  ⟨sheet157a,
    ⟨978,4330745,1231634000,166485000,266930000,829280000,
      #[986860443470, 1319547354696, 1429537785912, 1757790548031],#[1015072565162, 1837373796334, 2139848672936, 3247264531224]⟩,
    74,476,79,80671,56880534,specticket157,533827470692,715266346378⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999953, 714388, 15218211754, 4985975790101031926, 44769591, 76095048466080000, 48000, 244, 43, 690, 23899237, 253817930, 22863387821, 684396075, 7926054540, 71, 49⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3089)
  · exact (by decide : 700 ≤ 1054)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet157a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer157.1,spectral157,
    certified157a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1086/64 := by rw [hy]; norm_num [band,Band.y,data,sheet157a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet157a]
    have h₃ : c.hi ≤ 27.931750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet157a])
    have h₄ := c.wide_T5_157a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short157_mass g N
    norm_num [data,band,sheet157a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short157_spacing g N
  norm_num [data,band,sheet157a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case157
end
noncomputable section
namespace Second.Frames.Window.Deep.Case158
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
  ⟨sheet158a,
    ⟨976,4197502,1229597000,166879000,264590000,824340000,
      #[980513241291, 1310271727422, 1419301914130, 1744675402556],#[1001874486213, 1811335468119, 2109045667005, 3198625064539]⟩,
    74,476,79,79742,66209276,specticket158,533827470692,715266346378⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999953, 714388, 15296074255, 5639046206754229131, 44769591, 76095048466080000, 48000, 244, 43, 690, 23899237, 286471451, 22468167351, 684457633, 7985134190, 71, 49⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3105)
  · exact (by decide : 700 ≤ 1063)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet158a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer158.1,spectral158,
    certified158a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1095/64 := by rw [hy]; norm_num [band,Band.y,data,sheet158a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet158a]
    have h₃ : c.hi ≤ 28.041125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet158a])
    have h₄ := c.wide_T5_158a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short158_mass g N
    norm_num [data,band,sheet158a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short158_spacing g N
  norm_num [data,band,sheet158a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case158
end
noncomputable section
namespace Second.Frames.Window.Deep.Case159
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
  ⟨sheet159a,
    ⟨982,4610054,1235723000,165702000,265180000,825190000,
      #[981722413833, 1312221295755, 1421492924283, 1747592673573],#[1004424429264, 1816855950724, 2115676294993, 3209485070860]⟩,
    74,476,79,79742,68209776,specticket159,533827470692,715266346378⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999962, 769991, 15305035511, 6265122198330871304, 44769591, 76095048466080000, 48000, 244, 43, 690, 23899237, 317830854, 22422166811, 684518564, 8006076790, 71, 49⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3121)
  · exact (by decide : 700 ≤ 1068)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet159a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer159.1,spectral159,
    certified159a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1100/64 := by rw [hy]; norm_num [band,Band.y,data,sheet159a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [band,Band.h,data,sheet159a]
    have h₃ : c.hi ≤ 28.213000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet159a])
    have h₄ := c.wide_T5_159a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short159_mass g N
    norm_num [data,band,sheet159a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short159_spacing g N
  norm_num [data,band,sheet159a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case159
end
end

/- LoghatMidClosed159 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case154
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower154,
    by decide +kernel,SquareSum.centered69,⟨_,box154a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet154a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3040 ≤ 64*log N) (hu : 64*log N ≤ 3056) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((48:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet154a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet154a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3041:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3056:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case154
end
noncomputable section
namespace Second.Frames.Window.Deep.Case155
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower155,
    by decide +kernel,SquareSum.centered69,⟨_,box155a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet155a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3056 ≤ 64*log N) (hu : 64*log N ≤ 3072) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((48:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet155a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet155a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3057:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3072:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case155
end
noncomputable section
namespace Second.Frames.Window.Deep.Case156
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower156,
    by decide +kernel,SquareSum.centered69,⟨_,box156a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet156a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3072 ≤ 64*log N) (hu : 64*log N ≤ 3088) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((49:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet156a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet156a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3073:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3088:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case156
end
noncomputable section
namespace Second.Frames.Window.Deep.Case157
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower157,
    by decide +kernel,SquareSum.centered69,⟨_,box157a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet157a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3088 ≤ 64*log N) (hu : 64*log N ≤ 3104) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((49:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet157a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet157a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3089:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3104:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case157
end
noncomputable section
namespace Second.Frames.Window.Deep.Case158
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower158,
    by decide +kernel,SquareSum.centered69,⟨_,box158a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet158a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3104 ≤ 64*log N) (hu : 64*log N ≤ 3120) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((49:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet158a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet158a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3105:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3120:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case158
end
noncomputable section
namespace Second.Frames.Window.Deep.Case159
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower159,
    by decide +kernel,SquareSum.centered69,⟨_,box159a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet159a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3120 ≤ 64*log N) (hu : 64*log N ≤ 3136) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((49:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet159a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet159a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3121:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3136:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case159
end
end
