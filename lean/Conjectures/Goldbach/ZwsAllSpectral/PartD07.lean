import Conjectures.Goldbach.ZwsAllSpectral.PartD04
import Conjectures.Goldbach.ZwsAllSpectral.PartC08
import Conjectures.Goldbach.ZwsAllSpectral.PartD05
import Conjectures.Goldbach.ZwsAllSpectral.PartC07
import Conjectures.Goldbach.ZwsAllSpectral.PartD06

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatDeepSegment71 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case67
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
  ⟨sheet67a,
    ⟨1408,3584912847,1255667000,107904000,265100000,828410000,
      #[984856926876, 1315238283051, 1424482828498, 1750481652576],#[1010576127866, 1824775656660, 2124184445771, 3219562789602]⟩,
    518,36315,521,81101,239827843280,specticket67,377209605311,598654077103⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan100,117878001659, 117878001683, 999555, 11857737966, 15504407051, 29993769952969480432558, 5130064, 31940669256285000000, 1000000, 27, 54, 885, 2677385, 1513143269078, 21647811861, 687710592, 7573025640, 74, 67⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 100 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4225)
  · exact (by decide : 700 ≤ 1444)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet67a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner100.1,norm_outer100.1,spectral67,
    certified67a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1472/64 := by rw [hy]; norm_num [band,Band.y,data,sheet67a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet67a]
    have h₃ : c.hi ≤ 38.338000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet67a])
    have h₄ := c.wide_T5_67a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short67_mass g N
    norm_num [data,band,sheet67a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short67_spacing g N
  norm_num [data,band,sheet67a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm100,plain_upper100⟩,plain_lower67,
    by decide +kernel,SquareSum.paid100,⟨_,box67a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet67a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 66 ≤ log N) (hu : log N ≤ 67) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((67:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet67a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet67a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4225:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4288:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case67
end
noncomputable section
namespace Second.Frames.Window.Deep.Case68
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
  ⟨sheet68a,
    ⟨1408,3584912847,1255667000,107904000,264940000,827160000,
      #[983520754266, 1313706560893, 1422883904769, 1748686527253],#[1007894430347, 1820623524447, 2119504905338, 3213079693384]⟩,
    518,36315,521,79041,458135306685,specticket68,377209605311,598654077103⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan100,117878001659, 117878001683, 999674, 17612004058, 15552030249, 46506109590242867248904, 5086599, 33995648340427000000, 1000000, 27, 53, 885, 2677385, 2344617265988, 21339799529, 687838377, 8393162310, 74, 68⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 100 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4289)
  · exact (by decide : 700 ≤ 1468)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet68a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner100.1,norm_outer100.1,spectral68,
    certified68a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1494/64 := by rw [hy]; norm_num [band,Band.y,data,sheet68a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet68a]
    have h₃ : c.hi ≤ 38.931750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet68a])
    have h₄ := c.wide_T5_68a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short68_mass g N
    norm_num [data,band,sheet68a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short68_spacing g N
  norm_num [data,band,sheet68a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm100,plain_upper100⟩,plain_lower68,
    by decide +kernel,SquareSum.paid100,⟨_,box68a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet68a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 67 ≤ log N) (hu : log N ≤ 68) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((68:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet68a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet68a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4289:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4352:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case68
end
noncomputable section
namespace Second.Frames.Window.Deep.Case69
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
  ⟨sheet69a,
    ⟨1408,3584912847,1255667000,107904000,263340000,824090000,
      #[979485322303, 1307667220283, 1416188479758, 1740022122057],#[999490735075, 1803678073438, 2099384219731, 3181019617410]⟩,
    518,36315,521,78226,584534824045,specticket69,377209605311,598654077103⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan100,117878001659, 117878001683, 999763, 26092857457, 15574538808, 78523685409935176236733, 4738687, 66393192861621000000, 1000000, 28, 51, 885, 2677385, 3955596787597, 21213308007, 687962458, 8638045180, 74, 69⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 100 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4353)
  · exact (by decide : 700 ≤ 1495)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet69a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner100.1,norm_outer100.1,spectral69,
    certified69a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1517/64 := by rw [hy]; norm_num [band,Band.y,data,sheet69a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet69a]
    have h₃ : c.hi ≤ 39.447375 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet69a])
    have h₄ := c.wide_T5_69a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short69_mass g N
    norm_num [data,band,sheet69a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short69_spacing g N
  norm_num [data,band,sheet69a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm100,plain_upper100⟩,plain_lower69,
    by decide +kernel,SquareSum.paid100,⟨_,box69a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet69a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 68 ≤ log N) (hu : log N ≤ 69) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((69:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet69a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet69a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4353:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4416:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case69
end
noncomputable section
namespace Second.Frames.Window.Deep.Case70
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
  ⟨sheet70a,
    ⟨1472,9744803447,1300134000,102314000,265970000,830510000,
      #[987477155762, 1318945927257, 1428547943996, 1755617081440],#[1016009099530, 1835157416875, 2136397073471, 3238577889532]⟩,
    518,36315,521,77472,870358308391,specticket70,377209605311,598654077103⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan100,117878001659, 117878001683, 999798, 31615416359, 15547541464, 128659113197458564504827, 4709084, 70732040403998000000, 1000000, 28, 50, 885, 2677385, 6468107678253, 21430912711, 688082995, 7848345490, 74, 70⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 100 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4417)
  · exact (by decide : 700 ≤ 1513)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet70a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner100.1,norm_outer100.1,spectral70,
    certified70a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1539/64 := by rw [hy]; norm_num [band,Band.y,data,sheet70a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet70a]
    have h₃ : c.hi ≤ 40.228625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet70a])
    have h₄ := c.wide_T5_70a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short70_mass g N
    norm_num [data,band,sheet70a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short70_spacing g N
  norm_num [data,band,sheet70a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm100,plain_upper100⟩,plain_lower70,
    by decide +kernel,SquareSum.paid100,⟨_,box70a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet70a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 69 ≤ log N) (hu : log N ≤ 70) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((70:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet70a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet70a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4417:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4480:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case70
end
noncomputable section
namespace Second.Frames.Window.Deep.Case71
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
  ⟨sheet71a,
    ⟨1472,9744803447,1300134000,102314000,265820000,830120000,
      #[986997767861, 1318279197311, 1427819533964, 1754704155306],#[1015016712300, 1833292497227, 2134209884748, 3235198364035]⟩,
    518,36315,521,75549,1681642687504,specticket71,377209605311,598654077103⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan100,117878001659, 117878001683, 999854, 46795482739, 15604951410, 199582758322070514505584, 4423768, 135723422990993000000, 1000000, 28, 48, 885, 2677385, 10032719569993, 21115907673, 688200136, 8198164370, 74, 71⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 100 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4481)
  · exact (by decide : 700 ≤ 1537)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet71a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner100.1,norm_outer100.1,spectral71,
    certified71a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1561/64 := by rw [hy]; norm_num [band,Band.y,data,sheet71a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet71a]
    have h₃ : c.hi ≤ 40.822375 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet71a])
    have h₄ := c.wide_T5_71a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short71_mass g N
    norm_num [data,band,sheet71a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short71_spacing g N
  norm_num [data,band,sheet71a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm100,plain_upper100⟩,plain_lower71,
    by decide +kernel,SquareSum.paid100,⟨_,box71a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet71a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 70 ≤ log N) (hu : log N ≤ 71) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((71:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet71a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet71a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4481:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4544:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case71
end
end

/- LoghatDeepSegment66 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case62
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
  ⟨sheet62a,
    ⟨1280,485165196,1238461000,121257000,267270000,833600000,
      #[991345053462, 1324438946124, 1434575031162, 1763243520582],#[1024060397540, 1850599747120, 2154574816397, 3266928295753]⟩,
    314,18645,317,81094,28304743803,specticket62,407985994952,590802082307⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan92,127495623422, 127495623440, 999659, 1030067920, 15456819702, 2586588669313309921847, 8940034, 3226928046611250000, 250000, 81, 49, 796, 4641453, 130520847788, 21943487708, 687009833, 6855136120, 200, 62⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 92 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3905)
  · exact (by decide : 700 ≤ 1335)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet62a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner92.1,norm_outer92.1,spectral62,
    certified62a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1361/64 := by rw [hy]; norm_num [band,Band.y,data,sheet62a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet62a]
    have h₃ : c.hi ≤ 35.509875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet62a])
    have h₄ := c.wide_T5_62a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short62_mass g N
    norm_num [data,band,sheet62a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short62_spacing g N
  norm_num [data,band,sheet62a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm92,plain_upper92⟩,plain_lower62,
    by decide +kernel,SquareSum.paid92,⟨_,box62a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet62a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 61 ≤ log N) (hu : log N ≤ 62) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((62:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet62a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet62a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3905:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3968:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case62
end
noncomputable section
namespace Second.Frames.Window.Deep.Case63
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
  ⟨sheet63a,
    ⟨1280,485165196,1238461000,121257000,263770000,822900000,
      #[978576938733, 1307307732013, 1416001910611, 1740366205015],#[997834473311, 1803007980515, 2099121536911, 3182670723993]⟩,
    314,18645,317,80211,35220189711,specticket63,407985994952,590802082307⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan92,127495623422, 127495623440, 999756, 1462106950, 15601334262, 4239883798720508011812, 8222491, 6745461565902750000, 250000, 82, 48, 796, 4641453, 213793569965, 21197416234, 687158883, 7222000010, 74, 63⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 92 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3969)
  · exact (by decide : 700 ≤ 1367)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet63a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner92.1,norm_outer92.1,spectral63,
    certified63a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1391/64 := by rw [hy]; norm_num [band,Band.y,data,sheet63a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet63a]
    have h₃ : c.hi ≤ 35.978625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet63a])
    have h₄ := c.wide_T5_63a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short63_mass g N
    norm_num [data,band,sheet63a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short63_spacing g N
  norm_num [data,band,sheet63a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm92,plain_upper92⟩,plain_lower63,
    by decide +kernel,SquareSum.paid92,⟨_,box63a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet63a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 62 ≤ log N) (hu : log N ≤ 63) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((63:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet63a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet63a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3969:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4032:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case63
end
noncomputable section
namespace Second.Frames.Window.Deep.Case64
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
  ⟨sheet64a,
    ⟨1344,1318815735,1287269000,114226000,269830000,840010000,
      #[999283376509, 1335575842417, 1446764173193, 1778581910658],#[1040651988736, 1882057674981, 2191528647479, 3324263198361]⟩,
    314,18645,317,78856,65161850063,specticket64,407985994952,590802082307⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan92,127495623422, 127495623440, 999795, 1747735410, 15451350001, 6736752371805506311641, 8152824, 7182961141921000000, 250000, 83, 47, 796, 4641453, 338944502058, 21944896252, 687303275, 7287896230, 74, 64⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 92 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4033)
  · exact (by decide : 700 ≤ 1377)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet64a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner92.1,norm_outer92.1,spectral64,
    certified64a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1405/64 := by rw [hy]; norm_num [band,Band.y,data,sheet64a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet64a]
    have h₃ : c.hi ≤ 36.884875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet64a])
    have h₄ := c.wide_T5_64a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short64_mass g N
    norm_num [data,band,sheet64a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short64_spacing g N
  norm_num [data,band,sheet64a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm92,plain_upper92⟩,plain_lower64,
    by decide +kernel,SquareSum.paid92,⟨_,box64a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet64a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 63 ≤ log N) (hu : log N ≤ 64) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((64:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet64a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet64a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4033:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4096:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case64
end
noncomputable section
namespace Second.Frames.Window.Deep.Case65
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
  ⟨sheet65a,
    ⟨1344,1318815735,1287269000,114226000,270000000,839990000,
      #[999369801535, 1335876963882, 1447134411066, 1779161602984],#[1040875831928, 1882977923694, 2192715011311, 3326517813154]⟩,
    314,18645,317,77154,104588838213,specticket65,407985994952,590802082307⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan92,127495623422, 127495623440, 999853, 2463568582, 15491479390, 10762917088596403787165, 7595190, 14072297398462250000, 250000, 84, 45, 796, 4641453, 541313037882, 21704496974, 687443225, 7770301260, 74, 65⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 92 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4097)
  · exact (by decide : 700 ≤ 1400)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet65a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner92.1,norm_outer92.1,spectral65,
    certified65a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1428/64 := by rw [hy]; norm_num [band,Band.y,data,sheet65a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet65a]
    have h₃ : c.hi ≤ 37.525500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet65a])
    have h₄ := c.wide_T5_65a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short65_mass g N
    norm_num [data,band,sheet65a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short65_spacing g N
  norm_num [data,band,sheet65a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm92,plain_upper92⟩,plain_lower65,
    by decide +kernel,SquareSum.paid92,⟨_,box65a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet65a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 64 ≤ log N) (hu : log N ≤ 65) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((65:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet65a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet65a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4097:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4160:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case65
end
noncomputable section
namespace Second.Frames.Window.Deep.Case66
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
  ⟨sheet66a,
    ⟨1344,1318815735,1287269000,114226000,266050000,830450000,
      #[987467779882, 1319037843345, 1428672302747, 1755840046274],#[1016014121277, 1835452901227, 2136804903417, 3239449039320]⟩,
    314,18645,317,75900,155127794675,specticket66,407985994952,590802082307⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan92,127495623422, 127495623440, 999877, 2942145208, 15616437699, 17499103363845494865778, 7547741, 15000202331285250000, 250000, 86, 44, 796, 4641453, 878647323517, 21131900292, 687578934, 7272725080, 74, 66⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 92 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4161)
  · exact (by decide : 700 ≤ 1431)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet66a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner92.1,norm_outer92.1,spectral66,
    certified66a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1455/64 := by rw [hy]; norm_num [band,Band.y,data,sheet66a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet66a]
    have h₃ : c.hi ≤ 37.978625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet66a])
    have h₄ := c.wide_T5_66a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short66_mass g N
    norm_num [data,band,sheet66a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short66_spacing g N
  norm_num [data,band,sheet66a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm92,plain_upper92⟩,plain_lower66,
    by decide +kernel,SquareSum.paid92,⟨_,box66a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet66a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 65 ≤ log N) (hu : log N ≤ 66) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((66:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet66a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet66a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4161:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4224:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case66
end
end

/- LoghatDeepSegment102 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case99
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
  ⟨sheet99a,
    ⟨1984,29048849665248,1211906000,72480000,250390000,792230000,
      #[939889457293, 1251888317200, 1355087360877, 1662989619911],#[919672167616, 1652037815348, 1921189529311, 2904319809868]⟩,
    10404,522649,10427,77892,1040307244270227572,specticket99,256110085179,703384180318⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan148,80034401618, 80034401838, 999360, 93376729616902033, 15944319592, 180484206732840727041960260204, 129575, 2152236548858957125000000, 1000000, 54, 53, 885, 94054, 9117694678086381333, 19288233329, 690519289, 9201208360, 74, 99⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 148 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6273)
  · exact (by decide : 700 ≤ 2168)
  · exact (by decide : 0 < 18)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet99a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner148.1,norm_outer148.1,spectral99,
    certified99a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2186/64 := by rw [hy]; norm_num [band,Band.y,data,sheet99a]
    have h₂ : c.h = 18/64 := by rw [hh]; norm_num [band,Band.h,data,sheet99a]
    have h₃ : c.hi ≤ 55.869250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet99a])
    have h₄ := c.wide_T5_99a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short99_mass g N
    norm_num [data,band,sheet99a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short99_spacing g N
  norm_num [data,band,sheet99a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm148,plain_upper148⟩,plain_lower99,
    by decide +kernel,SquareSum.paid148,⟨_,box99a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet99a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 98 ≤ log N) (hu : log N ≤ 99) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((99:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet99a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet99a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6273:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6336:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case99
end
noncomputable section
namespace Second.Frames.Window.Deep.Case100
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
  ⟨sheet100a,
    ⟨2048,78962960182681,1243663000,69950000,251770000,796230000,
      #[944707212785, 1258427496121, 1362194708197, 1671794221835],#[929151543839, 1669385764247, 1941435367874, 2935208786087]⟩,
    10404,522649,10427,77500,1456177421280457014,specticket100,256110085179,703384180318⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan148,80034401618, 80034401838, 999479, 152431796083190261, 15917604062, 300558623096632628545460123520, 127370, 3181235571061994284000000, 1000000, 54, 52, 885, 94054, 15180522012693374788, 19458088207, 690578096, 8957546330, 74, 100⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 148 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6337)
  · exact (by decide : 700 ≤ 2188)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet100a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner148.1,norm_outer148.1,spectral100,
    certified100a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2208/64 := by rw [hy]; norm_num [band,Band.y,data,sheet100a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet100a]
    have h₃ : c.hi ≤ 56.588000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet100a])
    have h₄ := c.wide_T5_100a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short100_mass g N
    norm_num [data,band,sheet100a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short100_spacing g N
  norm_num [data,band,sheet100a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm148,plain_upper148⟩,plain_lower100,
    by decide +kernel,SquareSum.paid148,⟨_,box100a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet100a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 99 ≤ log N) (hu : log N ≤ 100) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((100:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet100a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet100a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6337:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6400:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case100
end
noncomputable section
namespace Second.Frames.Window.Deep.Case101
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
  ⟨sheet101a,
    ⟨2048,78962960182681,1243663000,69950000,252500000,798190000,
      #[947101475824, 1261733164550, 1365800672211, 1676298128375],#[933892936703, 1678209843452, 1951765744182, 2951096931787]⟩,
    10404,522649,10427,77126,1983441416997564368,specticket101,256110085179,703384180318⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan148,80034401618, 80034401838, 999530, 194568231189485229, 15913074410, 491606633531375403748618063475, 124365, 5484311738555714360000000, 1000000, 55, 50, 885, 94054, 24775174123345183203, 19534662509, 690635739, 8468436160, 74, 101⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 148 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6401)
  · exact (by decide : 700 ≤ 2210)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet101a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner148.1,norm_outer148.1,spectral101,
    certified101a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2230/64 := by rw [hy]; norm_num [band,Band.y,data,sheet101a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet101a]
    have h₃ : c.hi ≤ 57.244250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet101a])
    have h₄ := c.wide_T5_101a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short101_mass g N
    norm_num [data,band,sheet101a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short101_spacing g N
  norm_num [data,band,sheet101a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm148,plain_upper148⟩,plain_lower101,
    by decide +kernel,SquareSum.paid148,⟨_,box101a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet101a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 100 ≤ log N) (hu : log N ≤ 101) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((101:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet101a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet101a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6401:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6464:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case101
end
noncomputable section
namespace Second.Frames.Window.Deep.Case102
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
  ⟨sheet102a,
    ⟨2048,78962960182681,1243663000,69950000,252850000,799240000,
      #[948358495905, 1263426596120, 1367638262781, 1678566154698],#[936377733442, 1682724512970, 1957027390599, 2959096347521]⟩,
    10404,522649,10427,76433,3620035200798517054,specticket102,256110085179,703384180318⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan148,80034401618, 80034401838, 999617, 316291850442924921, 15920972943, 805253086731532244719144346183, 122117, 8546357122542126802000000, 1000000, 55, 49, 885, 94054, 40579373504875664264, 19558109042, 690692251, 7926156580, 74, 102⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 148 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6465)
  · exact (by decide : 700 ≤ 2233)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet102a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner148.1,norm_outer148.1,spectral102,
    certified102a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2253/64 := by rw [hy]; norm_num [band,Band.y,data,sheet102a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet102a]
    have h₃ : c.hi ≤ 57.884875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet102a])
    have h₄ := c.wide_T5_102a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short102_mass g N
    norm_num [data,band,sheet102a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short102_spacing g N
  norm_num [data,band,sheet102a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm148,plain_upper148⟩,plain_lower102,
    by decide +kernel,SquareSum.paid148,⟨_,box102a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet102a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 101 ≤ log N) (hu : log N ≤ 102) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((102:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet102a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet102a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6465:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6528:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case102
end
end

/- LoghatDeepSegment98 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case95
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
  ⟨sheet95a,
    ⟨1920,10686474581525,1234584000,75205000,253310000,799810000,
      #[949209322366, 1264855134076, 1369254929625, 1680749156844],#[938124137458, 1686639244216, 1961753893185, 2966929330510]⟩,
    6310,374494,6311,76765,149571200087836287,specticket95,270722429066,682723291003⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan140,84600759082, 84600759234, 999496, 10412889845608945, 15882872394, 25252744206731104578581936549, 225429, 633584040278720955000000, 1000000, 49, 53, 885, 163845, 1273081779384178110, 19508679933, 690271680, 10205309520, 74, 95⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 140 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6017)
  · exact (by decide : 700 ≤ 2076)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet95a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner140.1,norm_outer140.1,spectral95,
    certified95a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2096/64 := by rw [hy]; norm_num [band,Band.y,data,sheet95a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet95a]
    have h₃ : c.hi ≤ 53.838000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet95a])
    have h₄ := c.wide_T5_95a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short95_mass g N
    norm_num [data,band,sheet95a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short95_spacing g N
  norm_num [data,band,sheet95a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm140,plain_upper140⟩,plain_lower95,
    by decide +kernel,SquareSum.paid140,⟨_,box95a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet95a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 94 ≤ log N) (hu : log N ≤ 95) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((95:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet95a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet95a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6017:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6080:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case95
end
noncomputable section
namespace Second.Frames.Window.Deep.Case96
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
  ⟨sheet96a,
    ⟨1984,29048849665248,1267382000,72482000,253670000,801280000,
      #[950888046666, 1266980744304, 1371529461737, 1683466124619],#[941420543786, 1692272293662, 1968240156861, 2976479688404]⟩,
    6310,374494,6311,76319,207999761335736160,specticket96,270722429066,682723291003⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan140,84600759082, 84600759234, 999595, 16743215598319321, 15889819696, 41326867530967033340050271801, 222491, 832780680675336248000000, 1000000, 50, 52, 885, 163845, 2083128231180704755, 19533370689, 690335517, 9709183760, 74, 96⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 140 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6081)
  · exact (by decide : 700 ≤ 2099)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet96a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner140.1,norm_outer140.1,spectral96,
    certified96a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2119/64 := by rw [hy]; norm_num [band,Band.y,data,sheet96a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet96a]
    have h₃ : c.hi ≤ 54.478625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet96a])
    have h₄ := c.wide_T5_96a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short96_mass g N
    norm_num [data,band,sheet96a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short96_spacing g N
  norm_num [data,band,sheet96a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm140,plain_upper140⟩,plain_lower96,
    by decide +kernel,SquareSum.paid140,⟨_,box96a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet96a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 95 ≤ log N) (hu : log N ≤ 96) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((96:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet96a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet96a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6081:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6144:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case96
end
noncomputable section
namespace Second.Frames.Window.Deep.Case97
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
  ⟨sheet97a,
    ⟨1984,29048849665248,1267382000,72482000,254390000,802850000,
      #[952890292830, 1269883769160, 1374728066712, 1687550647809],#[945441771672, 1700122057069, 1977508949288, 2991045684803]⟩,
    6310,374494,6311,75494,375893854981257423,specticket97,270722429066,682723291003⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan140,84600759082, 84600759234, 999637, 21222715688933357, 15891146885, 67317834886719544990499411444, 215913, 1599395196027780704000000, 1000000, 50, 50, 885, 163845, 3387194429784711996, 19563167888, 690398038, 9387181220, 74, 97⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 140 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6145)
  · exact (by decide : 700 ≤ 2121)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet97a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner140.1,norm_outer140.1,spectral97,
    certified97a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2141/64 := by rw [hy]; norm_num [band,Band.y,data,sheet97a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet97a]
    have h₃ : c.hi ≤ 55.134875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet97a])
    have h₄ := c.wide_T5_97a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short97_mass g N
    norm_num [data,band,sheet97a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short97_spacing g N
  norm_num [data,band,sheet97a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm140,plain_upper140⟩,plain_lower97,
    by decide +kernel,SquareSum.paid140,⟨_,box97a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet97a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 96 ≤ log N) (hu : log N ≤ 97) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((97:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet97a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet97a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6145:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6208:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case97
end
noncomputable section
namespace Second.Frames.Window.Deep.Case98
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
  ⟨sheet98a,
    ⟨1984,29048849665248,1267382000,72482000,255110000,804790000,
      #[955258545704, 1273150908690, 1378291397119, 1691999613289],#[950171922417, 1708922075074, 1987810499563, 3006887058950]⟩,
    6310,374494,6311,75113,509920578138922594,specticket98,270722429066,682723291003⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan140,84600759082, 84600759234, 999709, 34042558266239715, 15887912025, 111587893323976999869843659251, 213541, 2036068779966364304000000, 1000000, 51, 49, 885, 163845, 5613539027904088027, 19666399400, 690459282, 8587727700, 74, 98⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 140 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 6209)
  · exact (by decide : 700 ≤ 2143)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet98a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner140.1,norm_outer140.1,spectral98,
    certified98a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2163/64 := by rw [hy]; norm_num [band,Band.y,data,sheet98a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet98a]
    have h₃ : c.hi ≤ 55.791125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet98a])
    have h₄ := c.wide_T5_98a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short98_mass g N
    norm_num [data,band,sheet98a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short98_spacing g N
  norm_num [data,band,sheet98a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm140,plain_upper140⟩,plain_lower98,
    by decide +kernel,SquareSum.paid140,⟨_,box98a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet98a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 97 ≤ log N) (hu : log N ≤ 98) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((98:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet98a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet98a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((6209:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6272:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case98
end
end

/- LoghatDeepChain102 -/
section
namespace ChenLoghat
open Real
open Second.Frames.Window.Deep
theorem deep62 (N : ℕ) (he : Even N) (hl : 56 ≤ log N) (hu : log N ≤ 62) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 57 with h57|h57
  · exact Case57.effective N he hl h57
  rcases le_total (log N) 58 with h58|h58
  · exact Case58.effective N he h57 h58
  rcases le_total (log N) 59 with h59|h59
  · exact Case59.effective N he h58 h59
  rcases le_total (log N) 60 with h60|h60
  · exact Case60.effective N he h59 h60
  rcases le_total (log N) 61 with h61|h61
  · exact Case61.effective N he h60 h61
  exact Case62.effective N he h61 hu
theorem deep102 (N : ℕ) (he : Even N) (hl : 62 ≤ log N) (hu : log N ≤ 102) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 63 with h63|h63
  · exact Case63.effective N he hl h63
  rcases le_total (log N) 64 with h64|h64
  · exact Case64.effective N he h63 h64
  rcases le_total (log N) 65 with h65|h65
  · exact Case65.effective N he h64 h65
  rcases le_total (log N) 66 with h66|h66
  · exact Case66.effective N he h65 h66
  rcases le_total (log N) 67 with h67|h67
  · exact Case67.effective N he h66 h67
  rcases le_total (log N) 68 with h68|h68
  · exact Case68.effective N he h67 h68
  rcases le_total (log N) 69 with h69|h69
  · exact Case69.effective N he h68 h69
  rcases le_total (log N) 70 with h70|h70
  · exact Case70.effective N he h69 h70
  rcases le_total (log N) 71 with h71|h71
  · exact Case71.effective N he h70 h71
  rcases le_total (log N) 72 with h72|h72
  · exact Case72.effective N he h71 h72
  rcases le_total (log N) 73 with h73|h73
  · exact Case73.effective N he h72 h73
  rcases le_total (log N) 74 with h74|h74
  · exact Case74.effective N he h73 h74
  rcases le_total (log N) 75 with h75|h75
  · exact Case75.effective N he h74 h75
  rcases le_total (log N) 76 with h76|h76
  · exact Case76.effective N he h75 h76
  rcases le_total (log N) 77 with h77|h77
  · exact Case77.effective N he h76 h77
  rcases le_total (log N) 78 with h78|h78
  · exact Case78.effective N he h77 h78
  rcases le_total (log N) 79 with h79|h79
  · exact Case79.effective N he h78 h79
  rcases le_total (log N) 80 with h80|h80
  · exact Case80.effective N he h79 h80
  rcases le_total (log N) 81 with h81|h81
  · exact Case81.effective N he h80 h81
  rcases le_total (log N) 82 with h82|h82
  · exact Case82.effective N he h81 h82
  rcases le_total (log N) 83 with h83|h83
  · exact Case83.effective N he h82 h83
  rcases le_total (log N) 84 with h84|h84
  · exact Case84.effective N he h83 h84
  rcases le_total (log N) 85 with h85|h85
  · exact Case85.effective N he h84 h85
  rcases le_total (log N) 86 with h86|h86
  · exact Case86.effective N he h85 h86
  rcases le_total (log N) 87 with h87|h87
  · exact Case87.effective N he h86 h87
  rcases le_total (log N) 88 with h88|h88
  · exact Case88.effective N he h87 h88
  rcases le_total (log N) 89 with h89|h89
  · exact Case89.effective N he h88 h89
  rcases le_total (log N) 90 with h90|h90
  · exact Case90.effective N he h89 h90
  rcases le_total (log N) 91 with h91|h91
  · exact Case91.effective N he h90 h91
  rcases le_total (log N) 92 with h92|h92
  · exact Case92.effective N he h91 h92
  rcases le_total (log N) 93 with h93|h93
  · exact Case93.effective N he h92 h93
  rcases le_total (log N) 94 with h94|h94
  · exact Case94.effective N he h93 h94
  rcases le_total (log N) 95 with h95|h95
  · exact Case95.effective N he h94 h95
  rcases le_total (log N) 96 with h96|h96
  · exact Case96.effective N he h95 h96
  rcases le_total (log N) 97 with h97|h97
  · exact Case97.effective N he h96 h97
  rcases le_total (log N) 98 with h98|h98
  · exact Case98.effective N he h97 h98
  rcases le_total (log N) 99 with h99|h99
  · exact Case99.effective N he h98 h99
  rcases le_total (log N) 100 with h100|h100
  · exact Case100.effective N he h99 h100
  rcases le_total (log N) 101 with h101|h101
  · exact Case101.effective N he h100 h101
  exact Case102.effective N he h101 hu
theorem positiveDeep102 (N : ℕ) (he : Even N) (hl : 56 ≤ log N) (hu : log N ≤ 102) :
    0 < ChenMiddle.count N := by
  have h : (0:ℝ) < ChenMiddle.count N := by
    rcases le_total (log N) 62 with h|h
    · exact lt_of_le_of_lt (by positivity) (deep62 N he hl h)
    exact lt_of_le_of_lt (by positivity) (deep102 N he h hu)
  exact_mod_cast h
end ChenLoghat
end
