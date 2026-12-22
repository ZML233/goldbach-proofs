import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Prices69
import Conjectures.Goldbach.ZwsEffective.Ceilings
import Conjectures.Goldbach.ZwsEffective.Weighted
import Conjectures.Goldbach.ZwsEffective.Series69

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidBlock153 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case148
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
  ⟨sheet148a,
    ⟨938,2318081,1189887000,174592000,266940000,828970000,
      #[986560133875, 1319261262951, 1429255231700, 1757520538281],#[1014481819383, 1836621087627, 2139042523937, 3246320638914]⟩,
    74,341,79,84704,22111924,specticket148,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999886, 505411, 14969485276, 1935485423803410124, 53723509, 43732501227600000, 48000, 234, 44, 690, 23899237, 99466308, 24042447100, 683812100, 8067089750, 71, 47⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2953)
  · exact (by decide : 700 ≤ 1002)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet148a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer148.1,spectral148,
    certified148a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1036/64 := by rw [hy]; norm_num [band,Band.y,data,sheet148a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet148a]
    have h₃ : c.hi ≤ 26.525500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet148a])
    have h₄ := c.wide_T5_148a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short148_mass g N
    norm_num [data,band,sheet148a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short148_spacing g N
  norm_num [data,band,sheet148a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case148
end
noncomputable section
namespace Second.Frames.Window.Deep.Case149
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
  ⟨sheet149a,
    ⟨948,2710111,1200492000,172518000,268840000,833570000,
      #[992296275949, 1327372164336, 1438146810222, 1768749551262],#[1026416538856, 1859442452581, 2165892082219, 3288141340939]⟩,
    74,341,79,84704,23476829,specticket149,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999886, 505411, 14971624123, 2072901841633726048, 53723509, 43732501227600000, 48000, 234, 44, 690, 23899237, 106337129, 24082862165, 683879777, 7555996750, 71, 47⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2961)
  · exact (by decide : 700 ≤ 1005)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet149a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer149.1,spectral149,
    certified149a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1039/64 := by rw [hy]; norm_num [band,Band.y,data,sheet149a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet149a]
    have h₃ : c.hi ≤ 26.728625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet149a])
    have h₄ := c.wide_T5_149a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short149_mass g N
    norm_num [data,band,sheet149a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short149_spacing g N
  norm_num [data,band,sheet149a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case149
end
noncomputable section
namespace Second.Frames.Window.Deep.Case150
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
  ⟨sheet150a,
    ⟨954,2976475,1206791000,171289000,269420000,836350000,
      #[995407793810, 1331201529263, 1442216844392, 1773532124994],#[1032785195702, 1870058831206, 2178053239095, 3305791204075]⟩,
    74,341,79,83868,27785315,specticket150,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999910, 557485, 14985499207, 2305669919483304149, 53723509, 43732501227600000, 48000, 234, 44, 690, 23899237, 118027607, 23996558620, 683946730, 7749278000, 71, 47⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2977)
  · exact (by decide : 700 ≤ 1010)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet150a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer150.1,spectral150,
    certified150a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1044/64 := by rw [hy]; norm_num [band,Band.y,data,sheet150a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet150a]
    have h₃ : c.hi ≤ 26.900500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet150a])
    have h₄ := c.wide_T5_150a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short150_mass g N
    norm_num [data,band,sheet150a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short150_spacing g N
  norm_num [data,band,sheet150a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case150
end
noncomputable section
namespace Second.Frames.Window.Deep.Case151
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
  ⟨sheet151a,
    ⟨958,3168441,1210977000,170476000,269240000,833630000,
      #[992605599477, 1328186114431, 1439123551172, 1770219035368],#[1027150697336, 1861876956555, 2168973560102, 3293794466345]⟩,
    74,341,79,83868,28323273,specticket151,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999910, 557485, 15022713031, 2570158662691094970, 53723509, 43732501227600000, 48000, 234, 44, 690, 23899237, 131252044, 23792170922, 684012971, 7932463780, 71, 47⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2993)
  · exact (by decide : 700 ≤ 1016)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet151a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer151.1,spectral151,
    certified151a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1050/64 := by rw [hy]; norm_num [band,Band.y,data,sheet151a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet151a]
    have h₃ : c.hi ≤ 27.056750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet151a])
    have h₄ := c.wide_T5_151a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short151_mass g N
    norm_num [data,band,sheet151a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short151_spacing g N
  norm_num [data,band,sheet151a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case151
end
noncomputable section
namespace Second.Frames.Window.Deep.Case152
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
  ⟨sheet152a,
    ⟨964,3479851,1217228000,169266000,269820000,835970000,
      #[995281995485, 1331582620150, 1442759975355, 1774568318893],#[1032653662351, 1871340739225, 2179884605649, 3309912900396]⟩,
    74,341,79,83868,29313453,specticket152,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999910, 557485, 15036581209, 2857495987811334089, 53723509, 43732501227600000, 48000, 239, 44, 690, 23899237, 145618910, 23720650013, 684078511, 7949263970, 71, 48⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3009)
  · exact (by decide : 700 ≤ 1021)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet152a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer152.1,spectral152,
    certified152a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1055/64 := by rw [hy]; norm_num [band,Band.y,data,sheet152a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet152a]
    have h₃ : c.hi ≤ 27.228625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet152a])
    have h₄ := c.wide_T5_152a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short152_mass g N
    norm_num [data,band,sheet152a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short152_spacing g N
  norm_num [data,band,sheet152a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case152
end
noncomputable section
namespace Second.Frames.Window.Deep.Case153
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
  ⟨sheet153a,
    ⟨968,3704282,1221364000,168465000,269650000,837300000,
      #[996490956609, 1332570140140, 1443680631293, 1775278580258],#[1035015234177, 1873875304228, 2182448996246, 3312267539729]⟩,
    74,341,79,83050,34770045,specticket153,533827470692,757277921862⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨centerPlan69,166821084591, 166821084598, 999929, 611380, 15068799222, 3191783682708127696, 53723509, 43732501227600000, 48000, 239, 44, 690, 23899237, 162387190, 23563602284, 684143360, 7927840610, 71, 48⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Ready := ⟨by decide +kernel,ap_cut_69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3025)
  · exact (by decide : 700 ≤ 1027)
  · exact (by decide : 0 < 34)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet153a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.solvent := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Tracked := by
  refine ⟨valid,calibrated,center_inner69.1,center_outer153.1,spectral153,
    certified153a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1061/64 := by rw [hy]; norm_num [band,Band.y,data,sheet153a]
    have h₂ : c.h = 34/64 := by rw [hh]; norm_num [band,Band.h,data,sheet153a]
    have h₃ : c.hi ≤ 27.384875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet153a])
    have h₄ := c.wide_T5_153a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short153_mass g N
    norm_num [data,band,sheet153a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short153_spacing g N
  norm_num [data,band,sheet153a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Second.Frames.Window.Deep.Case153
end
end

/- LoghatMidClosed153 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case148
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower148,
    by decide +kernel,SquareSum.centered69,⟨_,box148a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet148a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 2952 ≤ 64*log N) (hu : 64*log N ≤ 2960) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((47:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet148a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet148a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((2953:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((2960:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case148
end
noncomputable section
namespace Second.Frames.Window.Deep.Case149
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower149,
    by decide +kernel,SquareSum.centered69,⟨_,box149a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet149a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 2960 ≤ 64*log N) (hu : 64*log N ≤ 2976) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((47:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet149a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet149a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((2961:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((2976:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case149
end
noncomputable section
namespace Second.Frames.Window.Deep.Case150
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower150,
    by decide +kernel,SquareSum.centered69,⟨_,box150a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet150a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 2976 ≤ 64*log N) (hu : 64*log N ≤ 2992) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((47:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet150a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet150a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((2977:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((2992:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case150
end
noncomputable section
namespace Second.Frames.Window.Deep.Case151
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower151,
    by decide +kernel,SquareSum.centered69,⟨_,box151a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet151a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 2992 ≤ 64*log N) (hu : 64*log N ≤ 3008) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((47:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet151a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet151a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((2993:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3008:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case151
end
noncomputable section
namespace Second.Frames.Window.Deep.Case152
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower152,
    by decide +kernel,SquareSum.centered69,⟨_,box152a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet152a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3008 ≤ 64*log N) (hu : 64*log N ≤ 3024) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((48:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet152a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet152a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3009:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3024:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case152
end
noncomputable section
namespace Second.Frames.Window.Deep.Case153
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
  refine ⟨regular,estimate,⟨valid,rfl,center_norm69,center_upper69⟩,center_lower153,
    by decide +kernel,SquareSum.centered69,⟨_,box153a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet153a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 3024 ≤ 64*log N) (hu : 64*log N ≤ 3040) :
    (N:ℝ)/(71 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((48:ℕ):ℝ); norm_num; linarith only [hu])
    (by norm_num [data,band,Band.Z,sheet153a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet153a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3025:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3040:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((71:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case153
end
end
