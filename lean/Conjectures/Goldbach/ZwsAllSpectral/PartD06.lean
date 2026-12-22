import Conjectures.Goldbach.ZwsAllSpectral.PartD04
import Conjectures.Goldbach.ZwsAllSpectral.PartC08
import Conjectures.Goldbach.ZwsAllSpectral.PartD05
import Conjectures.Goldbach.ZwsAllSpectral.PartC07
import Conjectures.Goldbach.ZwsAllSpectral.PartC06

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Wide57Primary84 -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price57a (i : ℕ) := sheet57a.due i
set_option maxRecDepth 32768 in
theorem primary57a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1267/64) (hh : c.h = 28/64)
    (hd : 3585 ≤ d) (hd' : d ≤ 3648) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1152/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1152/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price57a (d-3585):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet57a c := by
    constructor
    · norm_num [sheet57a,hy]
    · norm_num [sheet57a,hh]
  have hx := certified57a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1152/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet57a.z : ℝ) = 84 := by norm_num [sheet57a]
  have hk : (sheet57a.k : ℝ) = 1152 := by norm_num [sheet57a]
  rw [hz,hk] at hx
  exact hx hμ
def price58a (i : ℕ) := sheet58a.due i
set_option maxRecDepth 32768 in
theorem primary58a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1271/64) (hh : c.h = 26/64)
    (hd : 3649 ≤ d) (hd' : d ≤ 3712) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price58a (d-3649):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet58a c := by
    constructor
    · norm_num [sheet58a,hy]
    · norm_num [sheet58a,hh]
  have hx := certified58a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet58a.z : ℝ) = 84 := by norm_num [sheet58a]
  have hk : (sheet58a.k : ℝ) = 1216 := by norm_num [sheet58a]
  rw [hz,hk] at hx
  exact hx hμ
def price59a (i : ℕ) := sheet59a.due i
set_option maxRecDepth 32768 in
theorem primary59a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1297/64) (hh : c.h = 26/64)
    (hd : 3713 ≤ d) (hd' : d ≤ 3776) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price59a (d-3713):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet59a c := by
    constructor
    · norm_num [sheet59a,hy]
    · norm_num [sheet59a,hh]
  have hx := certified59a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet59a.z : ℝ) = 84 := by norm_num [sheet59a]
  have hk : (sheet59a.k : ℝ) = 1216 := by norm_num [sheet59a]
  rw [hz,hk] at hx
  exact hx hμ
def price60a (i : ℕ) := sheet60a.due i
set_option maxRecDepth 32768 in
theorem primary60a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1329/64) (hh : c.h = 26/64)
    (hd : 3777 ≤ d) (hd' : d ≤ 3840) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price60a (d-3777):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet60a c := by
    constructor
    · norm_num [sheet60a,hy]
    · norm_num [sheet60a,hh]
  have hx := certified60a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet60a.z : ℝ) = 84 := by norm_num [sheet60a]
  have hk : (sheet60a.k : ℝ) = 1216 := by norm_num [sheet60a]
  rw [hz,hk] at hx
  exact hx hμ
def price61a (i : ℕ) := sheet61a.due i
set_option maxRecDepth 32768 in
theorem primary61a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1338/64) (hh : c.h = 26/64)
    (hd : 3841 ≤ d) (hd' : d ≤ 3904) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1280/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1280/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price61a (d-3841):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet61a c := by
    constructor
    · norm_num [sheet61a,hy]
    · norm_num [sheet61a,hh]
  have hx := certified61a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1280/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet61a.z : ℝ) = 84 := by norm_num [sheet61a]
  have hk : (sheet61a.k : ℝ) = 1280 := by norm_num [sheet61a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- LoghatDeepSegment61 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case58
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
  ⟨sheet58a,
    ⟨1216,178482301,1281154000,129356000,272440000,844040000,
      #[1004899471920, 1344465879336, 1456722704873, 1791753000267],#[1052711120510, 1907733150887, 2222287342110, 3374336416708]⟩,
    190,6859,191,80315,4143523842,specticket58,448466529249,597998404281⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan84,140145790390, 140145790403, 999833, 86249424, 15348580504, 366670836766692938289, 15100704, 1397568288800125000, 125000, 134, 44, 752, 8617807, 18489669677, 22743957809, 686362235, 4075361510, 200, 58⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3649)
  · exact (by decide : 700 ≤ 1245)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet58a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner84.1,norm_outer84.1,spectral58,
    certified58a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1271/64 := by rw [hy]; norm_num [band,Band.y,data,sheet58a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet58a]
    have h₃ : c.hi ≤ 33.416125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet58a])
    have h₄ := c.wide_T5_58a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short58_mass g N
    norm_num [data,band,sheet58a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short58_spacing g N
  norm_num [data,band,sheet58a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm84,plain_upper84⟩,plain_lower58,
    by decide +kernel,SquareSum.paid84,⟨_,box58a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet58a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 57 ≤ log N) (hu : log N ≤ 58) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((58:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet58a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet58a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3649:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3712:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case58
end
noncomputable section
namespace Second.Frames.Window.Deep.Case59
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
  ⟨sheet59a,
    ⟨1216,178482301,1281154000,129356000,270710000,841420000,
      #[1001227542859, 1338623599249, 1450172283996, 1783073150971],#[1044811560971, 1890830550251, 2202022521035, 3341284972078]⟩,
    190,6859,191,79378,5127453229,specticket59,448466529249,597998404281⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan84,140145790390, 140145790403, 999889, 117560710, 15393724234, 628829314973193403082, 15100704, 1397568288800125000, 125000, 136, 44, 752, 8617807, 31628904874, 22523934879, 686532367, 4072404310, 200, 59⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3713)
  · exact (by decide : 700 ≤ 1271)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet59a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner84.1,norm_outer84.1,spectral59,
    certified59a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1297/64 := by rw [hy]; norm_num [band,Band.y,data,sheet59a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet59a]
    have h₃ : c.hi ≤ 34.009875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet59a])
    have h₄ := c.wide_T5_59a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short59_mass g N
    norm_num [data,band,sheet59a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short59_spacing g N
  norm_num [data,band,sheet59a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm84,plain_upper84⟩,plain_lower59,
    by decide +kernel,SquareSum.paid84,⟨_,box59a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet59a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 58 ≤ log N) (hu : log N ≤ 59) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((59:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet59a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet59a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3713:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3776:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case59
end
noncomputable section
namespace Second.Frames.Window.Deep.Case60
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
  ⟨sheet60a,
    ⟨1216,178482301,1281154000,129356000,265450000,828890000,
      #[985550226942, 1316370922098, 1425758661406, 1752188340699],#[1012047465523, 1827998303074, 2128062028290, 3225939697502]⟩,
    190,6859,191,76985,9291696298,specticket60,448466529249,597998404281⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan84,140145790390, 140145790403, 999907, 133567220, 15634636765, 953762641808848375992, 13888694, 2924968227577125000, 125000, 138, 43, 752, 8617807, 47967947722, 21314253039, 686696827, 4200196660, 200, 60⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3777)
  · exact (by decide : 700 ≤ 1303)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet60a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner84.1,norm_outer84.1,spectral60,
    certified60a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1329/64 := by rw [hy]; norm_num [band,Band.y,data,sheet60a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet60a]
    have h₃ : c.hi ≤ 34.509875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet60a])
    have h₄ := c.wide_T5_60a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short60_mass g N
    norm_num [data,band,sheet60a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short60_spacing g N
  norm_num [data,band,sheet60a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm84,plain_upper84⟩,plain_lower60,
    by decide +kernel,SquareSum.paid84,⟨_,box60a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet60a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 59 ≤ log N) (hu : log N ≤ 60) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((60:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet60a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet60a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3777:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3840:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case60
end
noncomputable section
namespace Second.Frames.Window.Deep.Case61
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
  ⟨sheet61a,
    ⟨1280,485165196,1332468000,121390000,273960000,847920000,
      #[1009686193568, 1351151382240, 1464033085957, 1800933180207],#[1062831280125, 1926862823046, 2244746874349, 3409136218032]⟩,
    190,6859,191,76139,14741361300,specticket61,448466529249,597998404281⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan84,140145790390, 140145790403, 999936, 177940608, 15427886185, 1583179569761432746888, 13771020, 3115541814082125000, 125000, 140, 42, 752, 8617807, 79492696187, 22497316900, 686855896, 2739970750, 200, 61⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3841)
  · exact (by decide : 700 ≤ 1312)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet61a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner84.1,norm_outer84.1,spectral61,
    certified61a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1338/64 := by rw [hy]; norm_num [band,Band.y,data,sheet61a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet61a]
    have h₃ : c.hi ≤ 35.369250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet61a])
    have h₄ := c.wide_T5_61a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short61_mass g N
    norm_num [data,band,sheet61a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short61_spacing g N
  norm_num [data,band,sheet61a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm84,plain_upper84⟩,plain_lower61,
    by decide +kernel,SquareSum.paid84,⟨_,box61a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet61a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 60 ≤ log N) (hu : log N ≤ 61) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((61:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet61a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet61a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3841:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3904:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case61
end
end

/- LoghatDeepPiece57 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case57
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
  ⟨sheet57a,
    ⟨1152,65659970,1227064000,138224000,261420000,818470000,
      #[972728084723, 1298515230679, 1406245920082, 1727718217284],#[985717881257, 1778470688038, 2069965469073, 3136132210540]⟩,
    190,6859,191,82033,2070384456,specticket57,448466529249,597998404281⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan84,140145790390, 140145790403, 999792, 72770104, 15636661167, 232810493305788215884, 17294549, 482282789871625000, 125000, 132, 45, 752, 8617807, 11737408909, 21307243507, 686186134, 3889779130, 200, 57⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 84 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3585)
  · exact (by decide : 700 ≤ 1239)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet57a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner84.1,norm_outer84.1,spectral57,
    certified57a,⟨_,checked66⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1267/64 := by rw [hy]; norm_num [band,Band.y,data,sheet57a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [band,Band.h,data,sheet57a]
    have h₃ : c.hi ≤ 32.541125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet57a])
    have h₄ := c.wide_T5_57a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short57_mass g N
    norm_num [data,band,sheet57a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short57_spacing g N
  norm_num [data,band,sheet57a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm84,plain_upper84⟩,plain_lower57,
    by decide +kernel,SquareSum.paid84,⟨_,box57a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet57a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 56 ≤ log N) (hu : log N ≤ 57) :
    (N:ℝ)/(200 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((57:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet57a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet57a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((3585:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((3648:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((200:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case57
end
end

/- LoghatDeepSegment88 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case82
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
  ⟨sheet82a,
    ⟨1664,195729609429,1211969000,88557000,254930000,803760000,
      #[954127380717, 1271797810621, 1376863348632, 1690350570989],#[947957485402, 1705348056171, 1983744576630, 3001097938907]⟩,
    2321,98715,2333,79801,265967966451292,specticket82,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999325, 24184723786370, 15779707938, 44568563235423135291725276, 797861, 3849972710178760000000, 1000000, 39, 57, 885, 498354, 2252805384193036, 20082309260, 689300118, 9437617450, 74, 82⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5185)
  · exact (by decide : 700 ≤ 1785)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet82a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral82,
    certified82a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1807/64 := by rw [hy]; norm_num [band,Band.y,data,sheet82a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet82a]
    have h₃ : c.hi ≤ 46.416125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet82a])
    have h₄ := c.wide_T5_82a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short82_mass g N
    norm_num [data,band,sheet82a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short82_spacing g N
  norm_num [data,band,sheet82a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower82,
    by decide +kernel,SquareSum.paid124,⟨_,box82a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet82a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 81 ≤ log N) (hu : log N ≤ 82) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((82:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet82a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet82a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5185:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5248:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case82
end
noncomputable section
namespace Second.Frames.Window.Deep.Case83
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
  ⟨sheet83a,
    ⟨1728,532048240602,1249721000,84790000,255750000,806660000,
      #[957507641570, 1276198270355, 1381602280290, 1696097616562],#[954662593894, 1717130959196, 1997388592388, 3021492345141]⟩,
    2321,98715,2333,78220,565109647896710,specticket83,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999474, 38357484180538, 15796910965, 69392723171027899039183487, 787391, 4756528227257085000000, 1000000, 39, 56, 885, 498354, 3508231469143296, 19958823971, 689385658, 9961842490, 74, 83⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5249)
  · exact (by decide : 700 ≤ 1807)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet83a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral83,
    certified83a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1829/64 := by rw [hy]; norm_num [band,Band.y,data,sheet83a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet83a]
    have h₃ : c.hi ≤ 47.072375 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet83a])
    have h₄ := c.wide_T5_83a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short83_mass g N
    norm_num [data,band,sheet83a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short83_spacing g N
  norm_num [data,band,sheet83a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower83,
    by decide +kernel,SquareSum.paid124,⟨_,box83a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet83a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 82 ≤ log N) (hu : log N ≤ 83) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((83:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet83a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet83a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5249:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5312:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case83
end
noncomputable section
namespace Second.Frames.Window.Deep.Case84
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
  ⟨sheet84a,
    ⟨1728,532048240602,1249721000,84790000,256540000,807730000,
      #[959059011629, 1278741337904, 1384468576967, 1699936454519],#[957865417681, 1724156082471, 2005842904937, 3035399020834]⟩,
    2321,98715,2333,77595,753260136966337,specticket84,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999536, 48236226844281, 15769229800, 117325468946626296454333673, 756485, 9063658633396602000000, 1000000, 40, 54, 885, 498354, 5914962857107266, 20072137637, 689469162, 10275309380, 74, 84⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5313)
  · exact (by decide : 700 ≤ 1829)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet84a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral84,
    certified84a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1851/64 := by rw [hy]; norm_num [band,Band.y,data,sheet84a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet84a]
    have h₃ : c.hi ≤ 47.728625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet84a])
    have h₄ := c.wide_T5_84a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short84_mass g N
    norm_num [data,band,sheet84a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short84_spacing g N
  norm_num [data,band,sheet84a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower84,
    by decide +kernel,SquareSum.paid124,⟨_,box84a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet84a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 83 ≤ log N) (hu : log N ≤ 84) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((84:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet84a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet84a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5313:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5376:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case84
end
noncomputable section
namespace Second.Frames.Window.Deep.Case85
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
  ⟨sheet85a,
    ⟨1728,532048240602,1249721000,84790000,256890000,808180000,
      #[959722552703, 1279844363261, 1385714762321, 1701613528876],#[959240430985, 1727212230387, 2009528183106, 3041489431253]⟩,
    2321,98715,2333,76462,1317669609803502,specticket85,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999639, 75968876530949, 15793602018, 186584224550589676963530312, 737442, 14010973522391131000000, 1000000, 40, 53, 885, 498354, 9405880652736553, 19950550941, 689550702, 10376517590, 74, 85⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5377)
  · exact (by decide : 700 ≤ 1852)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet85a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral85,
    certified85a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1874/64 := by rw [hy]; norm_num [band,Band.y,data,sheet85a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet85a]
    have h₃ : c.hi ≤ 48.369250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet85a])
    have h₄ := c.wide_T5_85a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short85_mass g N
    norm_num [data,band,sheet85a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short85_spacing g N
  norm_num [data,band,sheet85a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower85,
    by decide +kernel,SquareSum.paid124,⟨_,box85a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet85a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 84 ≤ log N) (hu : log N ≤ 85) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((85:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet85a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet85a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5377:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5440:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case85
end
noncomputable section
namespace Second.Frames.Window.Deep.Case86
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
  ⟨sheet86a,
    ⟨1728,532048240602,1249721000,84790000,255740000,805900000,
      #[956749632635, 1275431528250, 1380830209189, 1695313802389],#[953206251101, 1715157628806, 1995237615079, 3018809641522]⟩,
    2321,98715,2333,75948,1739340776710014,specticket86,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999682, 95067232401732, 15819689300, 310823609839369933227866226, 719221, 21811611850698087000000, 1000000, 40, 51, 885, 498354, 15637338304962764, 19877908856, 689630345, 9842485390, 74, 86⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5441)
  · exact (by decide : 700 ≤ 1879)
  · exact (by decide : 0 < 18)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet86a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral86,
    certified86a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1897/64 := by rw [hy]; norm_num [band,Band.y,data,sheet86a]
    have h₂ : c.h = 18/64 := by rw [hh]; norm_num [band,Band.h,data,sheet86a]
    have h₃ : c.hi ≤ 48.884875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet86a])
    have h₄ := c.wide_T5_86a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short86_mass g N
    norm_num [data,band,sheet86a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short86_spacing g N
  norm_num [data,band,sheet86a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower86,
    by decide +kernel,SquareSum.paid124,⟨_,box86a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet86a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 85 ≤ log N) (hu : log N ≤ 86) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((86:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet86a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet86a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5441:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5504:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case86
end
noncomputable section
namespace Second.Frames.Window.Deep.Case87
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
  ⟨sheet87a,
    ⟨1792,1446257064292,1286099000,81334000,258400000,811910000,
      #[964354423022, 1286363137710, 1392854141854, 1710610531409],#[968599226221, 1744978433859, 2030402620655, 3073891989552]⟩,
    2321,98715,2333,75007,3249626631803873,specticket87,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999753, 148112307793640, 15795818412, 501352504805285624296074690, 698720, 36883934792771571000000, 1000000, 41, 50, 885, 498354, 25217581744797560, 20064522920, 689708157, 9240914200, 74, 87⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5505)
  · exact (by decide : 700 ≤ 1896)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet87a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral87,
    certified87a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1918/64 := by rw [hy]; norm_num [band,Band.y,data,sheet87a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet87a]
    have h₃ : c.hi ≤ 49.681750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet87a])
    have h₄ := c.wide_T5_87a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short87_mass g N
    norm_num [data,band,sheet87a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short87_spacing g N
  norm_num [data,band,sheet87a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower87,
    by decide +kernel,SquareSum.paid124,⟨_,box87a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet87a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 86 ≤ log N) (hu : log N ≤ 87) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((87:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet87a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet87a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5505:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5568:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case87
end
noncomputable section
namespace Second.Frames.Window.Deep.Case88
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
  ⟨sheet88a,
    ⟨1792,1446257064292,1286099000,81334000,259140000,814560000,
      #[967437452740, 1290366664212, 1397163176961, 1715829305398],#[974777585768, 1755816607889, 2042948292018, 3092626956648]⟩,
    2321,98715,2333,74575,4363304737519155,specticket88,305414531761,675225385349⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan124,95442041175, 95442041247, 999809, 230805438632725, 15794936578, 834385671456554117775406867, 680899, 58624146254312837000000, 1000000, 41, 48, 885, 498354, 41953020218773147, 20172311402, 689784200, 8264012130, 74, 88⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 124 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5569)
  · exact (by decide : 700 ≤ 1918)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet88a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner124.1,norm_outer124.1,spectral88,
    certified88a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1940/64 := by rw [hy]; norm_num [band,Band.y,data,sheet88a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet88a]
    have h₃ : c.hi ≤ 50.338000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet88a])
    have h₄ := c.wide_T5_88a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short88_mass g N
    norm_num [data,band,sheet88a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short88_spacing g N
  norm_num [data,band,sheet88a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm124,plain_upper124⟩,plain_lower88,
    by decide +kernel,SquareSum.paid124,⟨_,box88a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet88a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 87 ≤ log N) (hu : log N ≤ 88) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((88:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet88a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet88a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5569:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5632:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case88
end
end

/- LoghatDeepSegment94 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case89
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
  ⟨sheet89a,
    ⟨1792,1446257064292,1223852000,81328000,253860000,801550000,
      #[951273669194, 1267604810255, 1372231289768, 1684401847037],#[942208798422, 1693979990148, 1970291346635, 2979838601211]⟩,
    3827,268337,3833,77681,7652622964388097,specticket89,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999513, 712972216108942, 15835741165, 1366303776518205959038557822, 414160, 62391270339552063000000, 1000000, 44, 55, 885, 284824, 69031280605536218, 19746784564, 689858535, 10193388110, 74, 89⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5633)
  · exact (by decide : 700 ≤ 1943)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet89a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral89,
    certified89a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1963/64 := by rw [hy]; norm_num [band,Band.y,data,sheet89a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet89a]
    have h₃ : c.hi ≤ 50.416125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet89a])
    have h₄ := c.wide_T5_89a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short89_mass g N
    norm_num [data,band,sheet89a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short89_spacing g N
  norm_num [data,band,sheet89a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower89,
    by decide +kernel,SquareSum.paid132,⟨_,box89a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet89a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 88 ≤ log N) (hu : log N ≤ 89) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((89:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet89a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet89a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5633:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5696:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case89
end
noncomputable section
namespace Second.Frames.Window.Deep.Case90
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
  ⟨sheet90a,
    ⟨1856,3931334297145,1258953000,78147000,255350000,805880000,
      #[956486502079, 1274676225908, 1379916178298, 1693919268172],#[952591415401, 1712978534312, 1992463000217, 3013663963998]⟩,
    3827,268337,3833,76248,16204553907186480,specticket90,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999567, 901598857977543, 15844763261, 2127175118678889710003881064, 404915, 96910914758075671000000, 1000000, 44, 54, 885, 284824, 107265200337659933, 19662847978, 689931218, 10636111420, 74, 90⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5697)
  · exact (by decide : 700 ≤ 1963)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet90a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral90,
    certified90a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1985/64 := by rw [hy]; norm_num [band,Band.y,data,sheet90a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet90a]
    have h₃ : c.hi ≤ 51.134875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet90a])
    have h₄ := c.wide_T5_90a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short90_mass g N
    norm_num [data,band,sheet90a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short90_spacing g N
  norm_num [data,band,sheet90a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower90,
    by decide +kernel,SquareSum.paid132,⟨_,box90a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet90a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 89 ≤ log N) (hu : log N ≤ 90) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((90:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet90a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet90a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5697:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5760:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case90
end
noncomputable section
namespace Second.Frames.Window.Deep.Case91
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
  ⟨sheet91a,
    ⟨1856,3931334297145,1258953000,78147000,256090000,806880000,
      #[957937414640, 1277056080356, 1382598803529, 1697512885213],#[955583717627, 1719544809403, 2000365625124, 3026664919478]⟩,
    3827,268337,3833,75706,21830929541321728,specticket91,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999658, 1435860708277468, 15836124396, 3523793019315232092166356629, 400328, 119183118536926729000000, 1000000, 45, 53, 885, 284824, 177631470829965919, 19721126935, 690002304, 10575494450, 74, 91⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5761)
  · exact (by decide : 700 ≤ 1985)
  · exact (by decide : 0 < 22)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet91a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral91,
    certified91a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2007/64 := by rw [hy]; norm_num [band,Band.y,data,sheet91a]
    have h₂ : c.h = 22/64 := by rw [hh]; norm_num [band,Band.h,data,sheet91a]
    have h₃ : c.hi ≤ 51.791125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet91a])
    have h₄ := c.wide_T5_91a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short91_mass g N
    norm_num [data,band,sheet91a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short91_spacing g N
  norm_num [data,band,sheet91a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower91,
    by decide +kernel,SquareSum.paid132,⟨_,box91a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet91a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 90 ≤ log N) (hu : log N ≤ 91) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((91:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet91a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet91a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5761:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5824:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case91
end
noncomputable section
namespace Second.Frames.Window.Deep.Case92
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
  ⟨sheet92a,
    ⟨1856,3931334297145,1258953000,78147000,255730000,805750000,
      #[956595018446, 1275265059362, 1380659422339, 1695130808484],#[952907077718, 1714724478494, 1994757232325, 3018175753592]⟩,
    3827,268337,3833,74708,38825427562825136,specticket92,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999695, 1805621574503667, 15872020082, 5622008606930760816064421195, 387899, 221778915394643806000000, 1000000, 45, 51, 885, 284824, 282917140866811440, 19574881423, 690071844, 10280786720, 74, 92⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5825)
  · exact (by decide : 700 ≤ 2010)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet92a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral92,
    certified92a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2030/64 := by rw [hy]; norm_num [band,Band.y,data,sheet92a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet92a]
    have h₃ : c.hi ≤ 52.369250 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet92a])
    have h₄ := c.wide_T5_92a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short92_mass g N
    norm_num [data,band,sheet92a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short92_spacing g N
  norm_num [data,band,sheet92a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower92,
    by decide +kernel,SquareSum.paid132,⟨_,box92a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet92a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 91 ≤ log N) (hu : log N ≤ 92) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((92:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet92a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet92a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5825:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5888:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case92
end
noncomputable section
namespace Second.Frames.Window.Deep.Case93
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
  ⟨sheet93a,
    ⟨1920,10686474581525,1292863000,75208000,256460000,807350000,
      #[958633211593, 1278216503378, 1383910559227, 1699280157577],#[957024706042, 1722756855988, 2004240556432, 3033074999583]⟩,
    3827,268337,3833,74247,54171515871127496,specticket93,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999759, 2843733534903714, 15868204502, 9357317061215583198706847691, 382421, 295604242620575393000000, 1000000, 46, 50, 885, 284824, 470724366807813903, 19675468270, 690139889, 9528971150, 74, 93⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5889)
  · exact (by decide : 700 ≤ 2032)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet93a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral93,
    certified93a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2052/64 := by rw [hy]; norm_num [band,Band.y,data,sheet93a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet93a]
    have h₃ : c.hi ≤ 53.025500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet93a])
    have h₄ := c.wide_T5_93a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short93_mass g N
    norm_num [data,band,sheet93a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short93_spacing g N
  norm_num [data,band,sheet93a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower93,
    by decide +kernel,SquareSum.paid132,⟨_,box93a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet93a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 92 ≤ log N) (hu : log N ≤ 93) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((93:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet93a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet93a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5889:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5952:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case93
end
noncomputable section
namespace Second.Frames.Window.Deep.Case94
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
  ⟨sheet94a,
    ⟨1920,10686474581525,1292863000,75208000,257180000,809300000,
      #[961011370822, 1281493499578, 1387483760111, 1703738984022],#[961802822047, 1731640623281, 2014638984433, 3049060955008]⟩,
    3827,268337,3833,73812,73136353285110997,specticket94,286973900048,661184767888⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan132,89679343764, 89679343869, 999786, 3568988230319986, 15868085427, 15577542792179324768249335074, 369687, 597703869141575878000000, 1000000, 46, 48, 885, 284824, 782476013032743304, 19776097636, 690206486, 8556267940, 74, 94⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 132 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5953)
  · exact (by decide : 700 ≤ 2054)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet94a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner132.1,norm_outer132.1,spectral94,
    certified94a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 2074/64 := by rw [hy]; norm_num [band,Band.y,data,sheet94a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet94a]
    have h₃ : c.hi ≤ 53.681750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet94a])
    have h₄ := c.wide_T5_94a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short94_mass g N
    norm_num [data,band,sheet94a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short94_spacing g N
  norm_num [data,band,sheet94a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm132,plain_upper132⟩,plain_lower94,
    by decide +kernel,SquareSum.paid132,⟨_,box94a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet94a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 93 ≤ log N) (hu : log N ≤ 94) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((94:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet94a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet94a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5953:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((6016:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case94
end
end

/- LoghatDeepSegment81 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case77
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
  ⟨sheet77a,
    ⟨1600,72004899338,1240247000,92696000,257990000,811980000,
      #[964167768851, 1285658599326, 1391982899051, 1709234083926],#[968121266265, 1742899002571, 2027711070524, 3068741199123]⟩,
    1408,98715,1409,79809,27258004254209,specticket77,326763883778,631109051918⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan116,102113713680, 102113713731, 999437, 2028024115046, 15696417498, 3861291901059918396915005, 1480740, 727326299565675000000, 1000000, 35, 54, 885, 883352, 195128985483021, 20519849615, 688839086, 9308591950, 74, 77⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 116 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4865)
  · exact (by decide : 700 ≤ 1671)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet77a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner116.1,norm_outer116.1,spectral77,
    certified77a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1695/64 := by rw [hy]; norm_num [band,Band.y,data,sheet77a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet77a]
    have h₃ : c.hi ≤ 43.728625 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet77a])
    have h₄ := c.wide_T5_77a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short77_mass g N
    norm_num [data,band,sheet77a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short77_spacing g N
  norm_num [data,band,sheet77a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm116,plain_upper116⟩,plain_lower77,
    by decide +kernel,SquareSum.paid116,⟨_,box77a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet77a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 76 ≤ log N) (hu : log N ≤ 77) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((77:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet77a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet77a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4865:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4928:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case77
end
noncomputable section
namespace Second.Frames.Window.Deep.Case78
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
  ⟨sheet78a,
    ⟨1600,72004899338,1240247000,92696000,258810000,813750000,
      #[966430298684, 1288947113882, 1395608006387, 1713868160388],#[972731768966, 1751927268249, 2038377300871, 3085526869805]⟩,
    1408,98715,1409,78471,46490469717854,specticket78,326763883778,631109051918⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan116,102113713680, 102113713731, 999508, 2533801850436, 15693659045, 6241889132268494817998715, 1413813, 1348741813552997000000, 1000000, 35, 52, 885, 883352, 314695695554539, 20476208643, 688936021, 9957270670, 74, 78⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 116 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4929)
  · exact (by decide : 700 ≤ 1693)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet78a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner116.1,norm_outer116.1,spectral78,
    certified78a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1717/64 := by rw [hy]; norm_num [band,Band.y,data,sheet78a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet78a]
    have h₃ : c.hi ≤ 44.384875 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet78a])
    have h₄ := c.wide_T5_78a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short78_mass g N
    norm_num [data,band,sheet78a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short78_spacing g N
  norm_num [data,band,sheet78a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm116,plain_upper116⟩,plain_lower78,
    by decide +kernel,SquareSum.paid116,⟨_,box78a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet78a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 77 ≤ log N) (hu : log N ≤ 78) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((78:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet78a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet78a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4929:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4992:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case78
end
noncomputable section
namespace Second.Frames.Window.Deep.Case79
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
  ⟨sheet79a,
    ⟨1600,72004899338,1240247000,92696000,257510000,809290000,
      #[961207441570, 1282106166542, 1388230681131, 1704892498311],#[962274522720, 1733426367951, 2016925763543, 3053349536508]⟩,
    1408,98715,1409,77444,70412924144732,specticket79,326763883778,631109051918⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan116,102113713680, 102113713731, 999625, 3947801479689, 15731011820, 10162533719478900539361828, 1400626, 1528350755390264000000, 1000000, 35, 51, 885, 883352, 512150904991404, 20283678266, 689030502, 10132595040, 74, 79⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 116 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4993)
  · exact (by decide : 700 ≤ 1720)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet79a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner116.1,norm_outer116.1,spectral79,
    certified79a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1740/64 := by rw [hy]; norm_num [band,Band.y,data,sheet79a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet79a]
    have h₃ : c.hi ≤ 44.900500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet79a])
    have h₄ := c.wide_T5_79a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short79_mass g N
    norm_num [data,band,sheet79a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short79_spacing g N
  norm_num [data,band,sheet79a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm116,plain_upper116⟩,plain_lower79,
    by decide +kernel,SquareSum.paid116,⟨_,box79a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet79a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 78 ≤ log N) (hu : log N ≤ 79) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((79:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet79a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet79a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4993:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5056:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case79
end
noncomputable section
namespace Second.Frames.Window.Deep.Case80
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
  ⟨sheet80a,
    ⟨1664,195729609429,1279480000,88570000,259920000,816290000,
      #[969635469042, 1293540381467, 1400657141975, 1720282984442],#[979267087921, 1764554362155, 2053260329365, 3108812656973]⟩,
    1408,98715,1409,76183,131433888700908,specticket80,326763883778,631109051918⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan116,102113713680, 102113713731, 999673, 4914378782685, 15725534063, 16015484692447548849006212, 1334299, 3126430753483402000000, 1000000, 36, 49, 885, 883352, 805844934942737, 20315392361, 689122620, 10139658290, 74, 80⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 116 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5057)
  · exact (by decide : 700 ≤ 1738)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet80a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner116.1,norm_outer116.1,spectral80,
    certified80a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1762/64 := by rw [hy]; norm_num [band,Band.y,data,sheet80a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet80a]
    have h₃ : c.hi ≤ 45.681750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet80a])
    have h₄ := c.wide_T5_80a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short80_mass g N
    norm_num [data,band,sheet80a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short80_spacing g N
  norm_num [data,band,sheet80a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm116,plain_upper116⟩,plain_lower80,
    by decide +kernel,SquareSum.paid116,⟨_,box80a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet80a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 79 ≤ log N) (hu : log N ≤ 80) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((80:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet80a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet80a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5057:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5120:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case80
end
noncomputable section
namespace Second.Frames.Window.Deep.Case81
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
  ⟨sheet81a,
    ⟨1664,195729609429,1279480000,88570000,260680000,817930000,
      #[971731994302, 1296587824772, 1404016543044, 1724577524225],#[983563560948, 1772971892604, 2063205930445, 3124468139624]⟩,
    1408,98715,1409,75225,201214236226664,specticket81,326763883778,631109051918⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan116,102113713680, 102113713731, 999751, 7567064167975, 15735510155, 25888084053747221683984924, 1321839, 3598431990036172000000, 1000000, 36, 48, 885, 883352, 1302151188454838, 20285482018, 689212465, 10018580120, 74, 81⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 116 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 5121)
  · exact (by decide : 700 ≤ 1760)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet81a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner116.1,norm_outer116.1,spectral81,
    certified81a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1784/64 := by rw [hy]; norm_num [band,Band.y,data,sheet81a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet81a]
    have h₃ : c.hi ≤ 46.338000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet81a])
    have h₄ := c.wide_T5_81a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short81_mass g N
    norm_num [data,band,sheet81a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short81_spacing g N
  norm_num [data,band,sheet81a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm116,plain_upper116⟩,plain_lower81,
    by decide +kernel,SquareSum.paid116,⟨_,box81a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet81a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 80 ≤ log N) (hu : log N ≤ 81) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((81:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet81a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet81a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((5121:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((5184:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case81
end
end

/- LoghatDeepSegment76 -/
section
noncomputable section
namespace Second.Frames.Window.Deep.Case72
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
  ⟨sheet72a,
    ⟨1472,9744803447,1225458000,102275000,260120000,815930000,
      #[969404244986, 1293563456366, 1400760986498, 1720633511558],#[978875601429, 1764740788299, 2053676371781, 3110230636917]⟩,
    854,98715,857,80621,2195103211153,specticket72,350007308844,589198110091⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan108,109377284013, 109377284048, 999523, 175197064844, 15615516706, 346495888757956399498291, 2723079, 146271742116013000000, 1000000, 31, 54, 885, 1529231, 17507305089848, 20976686906, 688314023, 8813141690, 74, 72⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 108 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4545)
  · exact (by decide : 700 ≤ 1560)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet72a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner108.1,norm_outer108.1,spectral72,
    certified72a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1584/64 := by rw [hy]; norm_num [band,Band.y,data,sheet72a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet72a]
    have h₃ : c.hi ≤ 40.963000 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet72a])
    have h₄ := c.wide_T5_72a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short72_mass g N
    norm_num [data,band,sheet72a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short72_spacing g N
  norm_num [data,band,sheet72a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm108,plain_upper108⟩,plain_lower72,
    by decide +kernel,SquareSum.paid108,⟨_,box72a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet72a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 71 ≤ log N) (hu : log N ≤ 72) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((72:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet72a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet72a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4545:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4608:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case72
end
noncomputable section
namespace Second.Frames.Window.Deep.Case73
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
  ⟨sheet73a,
    ⟨1536,26489122130,1268032000,97257000,261830000,820270000,
      #[974764362027, 1301059810087, 1408960327511, 1730936423702],#[989809308816, 1785382651806, 2077905497700, 3147746877556]⟩,
    854,98715,857,78695,4826899240716,specticket73,350007308844,589198110091⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan108,109377284013, 109377284048, 999588, 216814721562, 15632703403, 533308650766881828521936, 2708664, 156305306360493000000, 1000000, 31, 53, 885, 1529231, 26890062525225, 20854658942, 688424790, 9239807230, 74, 73⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 108 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4609)
  · exact (by decide : 700 ≤ 1580)
  · exact (by decide : 0 < 26)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet73a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner108.1,norm_outer108.1,spectral73,
    certified73a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1606/64 := by rw [hy]; norm_num [band,Band.y,data,sheet73a]
    have h₂ : c.h = 26/64 := by rw [hh]; norm_num [band,Band.h,data,sheet73a]
    have h₃ : c.hi ≤ 41.681750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet73a])
    have h₄ := c.wide_T5_73a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short73_mass g N
    norm_num [data,band,sheet73a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short73_spacing g N
  norm_num [data,band,sheet73a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm108,plain_upper108⟩,plain_lower73,
    by decide +kernel,SquareSum.paid108,⟨_,box73a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet73a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 72 ≤ log N) (hu : log N ≤ 73) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((73:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet73a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet73a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4609:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4672:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case73
end
noncomputable section
namespace Second.Frames.Window.Deep.Case74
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
  ⟨sheet74a,
    ⟨1536,26489122130,1268032000,97257000,261750000,820080000,
      #[974526494015, 1300721934242, 1408589585370, 1730467259222],#[989321616904, 1784447835722, 2076805218258, 3146031407076]⟩,
    854,98715,857,78002,6271136108154,specticket74,350007308844,589198110091⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan108,109377284013, 109377284048, 999692, 330345674943, 15625941538, 895795729647265403341518, 2546093, 315141191243531000000, 1000000, 31, 51, 885, 1529231, 45135889216869, 20879834646, 688532563, 9438271990, 74, 74⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 108 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4673)
  · exact (by decide : 700 ≤ 1604)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet74a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner108.1,norm_outer108.1,spectral74,
    certified74a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1628/64 := by rw [hy]; norm_num [band,Band.y,data,sheet74a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet74a]
    have h₃ : c.hi ≤ 42.275500 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet74a])
    have h₄ := c.wide_T5_74a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short74_mass g N
    norm_num [data,band,sheet74a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short74_spacing g N
  norm_num [data,band,sheet74a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm108,plain_upper108⟩,plain_lower74,
    by decide +kernel,SquareSum.paid108,⟨_,box74a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet74a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 73 ≤ log N) (hu : log N ≤ 74) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((74:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet74a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet74a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4673:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4736:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case74
end
noncomputable section
namespace Second.Frames.Window.Deep.Case75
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
  ⟨sheet75a,
    ⟨1536,26489122130,1268032000,97257000,262530000,822320000,
      #[977228966446, 1304397495639, 1412586243873, 1735423246622],#[994831975294, 1794572753779, 2088630426215, 3164108871376]⟩,
    854,98715,857,76209,12435945074606,specticket75,350007308844,589198110091⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan108,109377284013, 109377284048, 999735, 407530318785, 15661210307, 1387044255868783011279156, 2546093, 315141191243531000000, 1000000, 32, 51, 885, 1529231, 69775500171787, 20667333126, 688637462, 9841848740, 74, 75⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 108 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4737)
  · exact (by decide : 700 ≤ 1626)
  · exact (by decide : 0 < 24)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet75a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner108.1,norm_outer108.1,spectral75,
    certified75a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1650/64 := by rw [hy]; norm_num [band,Band.y,data,sheet75a]
    have h₂ : c.h = 24/64 := by rw [hh]; norm_num [band,Band.h,data,sheet75a]
    have h₃ : c.hi ≤ 42.931750 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet75a])
    have h₄ := c.wide_T5_75a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short75_mass g N
    norm_num [data,band,sheet75a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short75_spacing g N
  norm_num [data,band,sheet75a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm108,plain_upper108⟩,plain_lower75,
    by decide +kernel,SquareSum.paid108,⟨_,box75a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet75a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 74 ≤ log N) (hu : log N ≤ 75) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((75:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet75a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet75a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4737:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4800:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case75
end
noncomputable section
namespace Second.Frames.Window.Deep.Case76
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
  ⟨sheet76a,
    ⟨1536,26489122130,1268032000,97257000,260180000,816300000,
      #[969807660510, 1294040711381, 1401263272473, 1721209444120],#[979676569901, 1766020470168, 2055128901040, 3112285306723]⟩,
    854,98715,857,75564,16050102999170,specticket76,350007308844,589198110091⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def costs : Costs :=
  ⟨boxPlan108,109377284013, 109377284048, 999802, 612123530038, 15721249535, 2317821111276508182861549, 2393178, 679025724362979000000, 1000000, 32, 49, 885, 1529231, 116537130380082, 20429210433, 688739600, 9295760020, 74, 76⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem valid : data.Valid := ⟨by decide +kernel,ap_cut 108 (by decide)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem regular : data.band.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 4801)
  · exact (by decide : 700 ≤ 1655)
  · exact (by decide : 0 < 20)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,band,data,sheet76a]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem calibrated : data.feasible := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem estimate : data.Reflects := by
  refine ⟨valid,calibrated,norm_inner108.1,norm_outer108.1,spectral76,
    certified76a,⟨_,checked102⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1675/64 := by rw [hy]; norm_num [band,Band.y,data,sheet76a]
    have h₂ : c.h = 20/64 := by rw [hh]; norm_num [band,Band.h,data,sheet76a]
    have h₃ : c.hi ≤ 43.416125 := hv.trans (by
      norm_num [band,Band.peak,Band.aux,Band.Z,Band.h,data,sheet76a])
    have h₄ := c.wide_T5_76a g h₁ h₂ h₃ hc d
    norm_num [data,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short76_mass g N
    norm_num [data,band,sheet76a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short76_spacing g N
  norm_num [data,band,sheet76a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32768 in
theorem complete : Proof data costs := by
  refine ⟨regular,estimate,⟨valid,rfl,norm108,plain_upper108⟩,plain_lower76,
    by decide +kernel,SquareSum.paid108,⟨_,box76a⟩,by decide +kernel,?_,?_,?_,?_,by decide⟩
  · norm_num [costs,ChenLoghat.Rough.beyondU,ChenLoghat.Rough.Zone.tailU,read57,unit57]
  · norm_num [data,band,sheet76a,Band.stop]
  · norm_num [Costs.rate,costs]
  norm_num [Costs.start,Costs.margin,Costs.base,costs]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem effective (N : ℕ) (he : Even N) (hl : 75 ≤ log N) (hu : log N ≤ 76) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := complete.interval (N:=N) ChenTent.lines he (by linarith only [hl])
    (by change log N ≤ ((76:ℕ):ℝ); norm_num; exact hu)
    (by norm_num [data,band,Band.Z,sheet76a]; linarith only [hl])
    (by norm_num [data,band,Band.y,sheet76a]; linarith only [hl])
    (by norm_num [Costs.weight,costs]; linarith only [hu])
    (by norm_num [Costs.weight,Costs.margin,read57,unit57,costs]; linarith only [hl])
    (by decide)
    (by change ((4801:ℕ):ℝ) ≤ _; norm_num; linarith only [hl])
    (by change _ ≤ ((4864:ℕ):ℝ); norm_num; linarith only [hu])
  change (N:ℝ)/(((74:ℕ):ℝ)*log N^2) < _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h
end Second.Frames.Window.Deep.Case76
end
end
