import Conjectures.Goldbach.ZwsAllSpectral.High102P15

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection
namespace Packets.HalfLine
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
namespace Tile
def VerifiedLow (L : List ℕ) (m : Tile) : Prop :=
  m.gate ≤ 8192 ∧ log L.prod ≤ 40 ∧
  ((m.way = 0 ∧ ∀ H : ℝ, 99 ≤ H →
    6 * 1.00001 * 2^L.length * baseFee (H/2-m.start) L ≤ m.fee H) ∨
  (∃ (J I : List ℕ) (rev : Bool) (j : ℕ), L = J ++ I ∧
    m.way = (if rev then 2 else 1) ∧ parity rev j ∧ 0.19 ≤ v L ∧
    (J.map g).sum ≤ 1 ∧ 0.0003 + bias rev j J ≤ m.adj ∧
    ∀ H : ℝ, 99 ≤ H → 6 * (fees (H/2-m.start) I J j / v J) ≤ m.fee H))
end Tile
theorem tileLow0 : Tile.VerifiedLow [] ⟨0,0,18750188,1554015541,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tileLow1 : Tile.VerifiedLow [] ⟨0,832,18750188,1432139322,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tileLow2 : Tile.VerifiedLow [] ⟨0,1264,18750188,1368857439,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tileLow3 : Tile.VerifiedLow [3] ⟨0,256,37500376,3074228730,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tileLow4 : Tile.VerifiedLow [3] ⟨0,1056,37500376,2839851386,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tileLow5 : Tile.VerifiedLow [3] ⟨0,1464,37500376,2720318941,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tileLow6 : Tile.VerifiedLow [5,3] ⟨0,1587,75000751,5489275905,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tileLow7 : Tile.VerifiedLow [5,3] ⟨0,1888,75000751,5312906954,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tileLow8 : Tile.VerifiedLow [7,5,3] ⟨0,1946,150001501,10849733897,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tileLow9 : Tile.VerifiedLow [7,5,3] ⟨0,2272,150001501,10467698826,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tileLow10 : Tile.VerifiedLow [11,7,5,3] ⟨1,2408,282222223,19909061258,77075⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp11,logUp7,logUp5]
theorem tileLow11 : Tile.VerifiedLow [11,7,5,3] ⟨0,2470,300003001,21190706205,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tileLow12 : Tile.VerifiedLow [11,7,5,3] ⟨0,2784,300003001,20454761346,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tileLow13 : Tile.VerifiedLow [13,11,7,5,3] ⟨1,2592,487676768,34353714122,211755⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp13,logUp11,logUp7,logUp5]
theorem tileLow14 : Tile.VerifiedLow [13,11,7,5,3] ⟨1,2688,551515152,38995491613,23203⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp13,logUp11,logUp7]
theorem tileLow15 : Tile.VerifiedLow [13,11,7,5,3] ⟨0,2944,600006001,41698499981,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15015]
theorem tileLow16 : Tile.VerifiedLow [17,13,11,7,5,3] ⟨1,2792,924282829,65834185278,60913⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp17,logUp13,logUp11,logUp7]
theorem tileLow17 : Tile.VerifiedLow [17,13,11,7,5,3] ⟨0,3584,1200012001,80796830761,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp255255]
theorem tileLow18 : Tile.VerifiedLow [19,17,13,11,7,5,3] ⟨1,2912,1435893049,102307023494,116369⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow19 : Tile.VerifiedLow [19,17,13,11,7,5,3] ⟨2,3416,2092587047,146505064960,7833⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow20 : Tile.VerifiedLow [19,17,13,11,7,5,3] ⟨0,4096,2400024001,159060289788,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp4849845]
theorem tileLow21 : Tile.VerifiedLow [23,19,17,13,11,7,5,3] ⟨1,3040,2098473135,149046299236,181831⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow22 : Tile.VerifiedLow [23,19,17,13,11,7,5,3] ⟨2,3592,3559751238,249641971159,13462⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow23 : Tile.VerifiedLow [23,19,17,13,11,7,5,3] ⟨2,2760,1141526187,80875302786,635601⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow24 : Tile.VerifiedLow [23,19,17,13,11,7,5,3] ⟨1,3360,2736437768,192420813965,46592⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow25 : Tile.VerifiedLow [23,19,17,13,11,7,5,3] ⟨2,3144,1744965623,122416799848,281585⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp23,logUp19,logUp17,logUp13]
theorem tileLow26 : Tile.VerifiedLow [29,23,19,17,13,11,7,5,3] ⟨2,2456,923815485,66109255352,1957785⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow27 : Tile.VerifiedLow [29,23,19,17,13,11,7,5,3] ⟨1,3176,2918606193,206186645309,248731⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow28 : Tile.VerifiedLow [29,23,19,17,13,11,7,5,3] ⟨2,3816,5712345784,397835298684,20473⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow29 : Tile.VerifiedLow [29,23,19,17,13,11,7,5,3] ⟨1,3488,3937034753,276025387980,71637⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow30 : Tile.VerifiedLow [29,23,19,17,13,11,7,5,3] ⟨2,3224,2182479134,152569783443,399590⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tileLow31 : Tile.VerifiedLow [31,29,23,19,17,13,11,7,5,3] ⟨1,3248,3911207564,276253570056,324611⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow32 : Tile.VerifiedLow [31,29,23,19,17,13,11,7,5,3] ⟨2,3968,8727287825,606221958240,29549⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow33 : Tile.VerifiedLow [31,29,23,19,17,13,11,7,5,3] ⟨2,2872,1654328403,116694294870,1016034⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow34 : Tile.VerifiedLow [31,29,23,19,17,13,11,7,5,3] ⟨1,3536,5415793671,381000080999,102170⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow35 : Tile.VerifiedLow [31,29,23,19,17,13,11,7,5,3] ⟨1,3936,7632061834,530512704163,39552⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13],[11,7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tileLow36 : Tile.VerifiedLow [37,31,29,23,19,17,13,11,7,5,3] ⟨2,2536,1250424745,89265685254,2603101⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow37 : Tile.VerifiedLow [37,31,29,23,19,17,13,11,7,5,3] ⟨1,3352,5076870544,356999952837,399308⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tileLow38 : Tile.VerifiedLow [37,31,29,23,19,17,13,11,7,5,3] ⟨2,3296,3124589794,218366882217,654988⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tileLow39 : Tile.VerifiedLow [41,37,31,29,23,19,17,13,11,7,5,3] ⟨2,2960,2206460554,155086391086,1378888⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tileLow40 : Tile.VerifiedLow [41,37,31,29,23,19,17,13,11,7,5,3] ⟨1,3672,9238041769,649452720770,167968⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
set_option maxHeartbeats 5000000 in
lemma menu_check_low (i : ℕ) (hi : i ≤ 29) :
    ∀ m ∈ menu i, Tile.VerifiedLow (opening.drop (29-i)) m := by
  interval_cases i
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow0,tileLow1,tileLow2,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow3,tileLow4,tileLow5,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow6,tileLow7,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow8,tileLow9,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow10,tileLow11,tileLow12,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow13,tileLow14,tileLow15,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow16,tileLow17,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow18,tileLow19,tileLow20,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow21,tileLow22,tileLow23,tileLow24,tileLow25,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow26,tileLow27,tileLow28,tileLow29,tileLow30,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow31,tileLow32,tileLow33,tileLow34,tileLow35,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow36,tileLow37,tileLow38,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tileLow39,tileLow40,by simp⟩
  all_goals simp [menu]
theorem menu_valid_low : ∀ L : List ℕ, L <:+ opening → ∀ m ∈ menu L.length, Tile.VerifiedLow L m := by
  intro L hL
  have hn : L.length ≤ 29 := hL.length_le
  have he : opening.drop (29-L.length) = L := by
    change opening.drop (opening.length - L.length) = L
    obtain ⟨J,hj⟩ := hL
    rw [←hj,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have ht := menu_check_low L.length hn
  rw [he] at ht
  exact ht
end
section
open SpectralChen
open SpectralChen.Lanes
namespace Tile
variable {m : Tile} {cfg : OpeningGroup} {X : Pair} {x : ℝ}
set_option maxHeartbeats 5000000 in
lemma prices_low (ht : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n))
    (hH : 99 ≤ (cfg.H:ℝ)) (ha : m.applies cfg = true) (hk : k < cfg.n) :
    m.fee cfg.H * exp (-(k*(1/(cfg.K:ℝ)))) + m.adj ≤ val (lane (m.bank cfg) k) := by
  have hH' : 80 ≤ cfg.H := by exact_mod_cast (show (80:ℝ) ≤ cfg.H by linarith only [hH])
  have hA : m.fee cfg.H ≤ (m.upA cfg:ℝ)/Lanes.S := by
    have h₀ := rounding ((m.a*(cfg.H-80)+m.b)*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hH',Nat.cast_ofNat,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold fee upA
    linarith only [h₀]
  have hC : m.adj ≤ (m.upC:ℝ)/Lanes.S := by
    have h₀ := rounding (m.c*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold adj upC
    linarith only [h₀]
  rw [applies,decide_eq_true_eq] at ha
  obtain ⟨L,r,hK,hf⟩ := ht.main
  have h₁ : exp (-(k*(1/(cfg.K:ℝ)))) ≤ lane (fast cfg.K cfg.n) k / (expUnit:ℝ) := by
    have h₂ := hf.half hk
    rw [show (-(k*(1/(cfg.K:ℝ)))) = -(k*(1/(L:ℝ)))/2 by
      rw [hK,Nat.cast_mul,Nat.cast_ofNat];ring]
    exact h₂
  have hs : ∀ i < cfg.n, lane (fill cfg.n Lanes.E) i ≤ Lanes.E := by
    intro i hi
    rw [lane_fill hi (by decide : Lanes.E < Lanes.B)]
  rw [Lanes.val,bank,lane_quote hk ha.1 ha.2 ht.fast_max hs,lane_fill hk (by decide : Lanes.E < Lanes.B)]
  apply (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le) hC).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (m.upA cfg:ℝ)/Lanes.S))
    (le_refl ((m.upC:ℝ)/Lanes.S))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (rounded_ratio (m.upA cfg*lane (fast cfg.K cfg.n) k + m.upC*Lanes.E)) Lanes.positive.le)
  push_cast
  change _ ≤ ((m.upA cfg:ℝ) * lane (fast cfg.K cfg.n) k + m.upC * (expUnit:ℝ)) / expUnit / Lanes.S
  have hp := expUnit_pos
  have hS := Lanes.positive
  exact le_of_eq (by field_simp)
end Tile
end
section
namespace Tile
set_option maxHeartbeats 5000000 in
theorem apply_priceLow {m : Tile} {L : List ℕ} (hm : VerifiedLow L m)
    (B : Base N q b z P) (hL : 99 ≤ log N) (hH : log N ≤ H) (hH' : 99 ≤ H)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ L) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hg : m.start ≤ k*h) :
    m.Enforces (value (data N q z P) 1 L A) (m.fee H * exp (-(k*h)) + m.adj) := by
  obtain ⟨hgate,hsize,hit⟩ := hm
  have ht₀ : m.start ≤ 32 := by
    unfold start
    have hh : (m.gate:ℝ) ≤ 8192 := by exact_mod_cast hgate
    linarith only [hh]
  have hl : 10 ≤ H/2 - m.start := by linarith only [ht₀,hL,hH]
  have hl' : t-k*h ≤ H/2 - m.start := by linarith only [ht,hH,hg]
  rcases hit with ⟨_,hi⟩ | ⟨J,I,rev,j,rfl,hw,hr,hv,hs,hb,hi⟩
  · have h₁ := direct99 B hL hR ha ht hx hf hl hl' hsize
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le)
    have h₃ := h₂.trans (le_add_of_nonneg_right (show 0 ≤ m.adj by unfold adj; positivity))
    exact ⟨fun _ => (le_abs_self _).trans h₃,fun _ => (neg_le_abs _).trans h₃⟩
  · have h₁ := optional99 B hL hc hR ha hact ht hx hf hl hl' hsize hv hs hr
    have h₂ := h₁.trans (add_le_add hb (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le))
    rw [add_comm m.adj] at h₂
    cases rev <;> simp [sg] at h₂ hw <;> simp [Enforces,hw,h₂]
end Tile
end
section
open SpectralChen.Lanes
section
variable {cfg : OpeningGroup} {X : Pair} {H' : ℕ} {Z : ℝ}
structure ReadyLow (cfg : OpeningGroup) (N q : ℕ) (z t : ℝ) (P : List ℕ) : Prop where
  low : 99 ≤ log N
  group : 99 ≤ (cfg.H:ℝ)
  high : log N ≤ cfg.H
  half : t ≤ log N/2
  lattice : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven)
  cap : Cap (data N q z P) 1 1.0005 (P ++ seven)
  prices : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n)
  fit : ∀ k : ℕ, k*(1/(cfg.K:ℝ)) ≤ cfg.H/2 → k < cfg.n
lemma ReadyLow.endtime (h : ReadyLow cfg N q z t P) : t ≤ (cfg.H:ℝ)/2 :=
  h.half.trans (by linarith only [h.high])
set_option maxHeartbeats 5000000 in
theorem apply_tilesLow (B : Base N q b z P) (ready : ReadyLow cfg N q z t P)
    (hR : P ++ seven = K ++ I) {M : List Tile}
    (hv : ∀ m ∈ M, Tile.VerifiedLow I m)
    (hm : M.all (fun m => m.applies cfg) = true) (hx : X.wide cfg.n)
    (hc : Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 X)) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (spend cfg M X)) := by
  induction M generalizing X with
  | nil => exact hc
  | cons m M ih =>
    rw [List.all_cons,Bool.and_eq_true] at hm
    apply ih (fun x h => hv _ (List.mem_cons_of_mem _ h)) hm.2 (m.wide hx)
    intro A ha hact k hf
    have hk : k*(1/(cfg.K:ℝ)) ≤ (cfg.H:ℝ)/2 := by
      have hn : 0 ≤ (data N q z P).logProduct A := by
        unfold Sample.logProduct
        apply add_nonneg (log_natCast_nonneg _)
        clear * - A
        induction A with
        | nil => simp
        | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
      exact hf.trans ((sub_le_self _ hn).trans ready.endtime)
    have hi := ready.fit k hk
    apply Tile.enclose hx hi (hc A ha hact k hf)
    intro hg
    have hᵥ := Tile.apply_priceLow (hv _ List.mem_cons_self) B ready.low ready.high ready.group ready.lattice
      hR ha hact ready.half (by positivity) hf (Tile.gate_le ready.prices.pos hg)
    exact hᵥ.mono (Tile.prices_low ready.prices ready.group hm.1 hi)
set_option maxHeartbeats 5000000 in
theorem executeLow (B : Base N q b z P) (ready : ReadyLow cfg N q z t P)
    (hb : (zP cfg H').seed false < lim)
    (h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)))
    (hR : P ++ seven = K ++ I) (hs : I <:+ opening) (hr : (replay cfg H' I).2 = true) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (replay cfg H' I).1) := by
  have hlim : OpeningGroup.capInt false < lim := by decide
  have hcap := OpeningGroup.cap_le false
  induction I generalizing K with
  | nil =>
    have hx : (SpectralChen.Lanes.start cfg.n (OpeningGroup.capInt false)
      ((zP cfg H').seed false)).bounded cfg.n := ⟨fits_fill _ hb,fits_fill _ hlim⟩
    have hseed : 2*(H':ℝ) ≤ val ((zP cfg H').seed false) := by
      rw [OpeningGroup.seed_val]
      simp [zP]
    apply apply_tilesLow B ready hR (menu_valid_low [] hs) hr hx.wide
    rw [List.append_nil] at hR
    subst K
    exact h₀.guards ready.endtime (guards_start hlim hb hcap hseed ready.fit)
  | cons p I ih =>
    have hprev : P ++ seven = (K ++ [p]) ++ I := by simp [hR]
    have hleft : I <:+ opening := by
      obtain ⟨J,hj⟩ := hs
      exact ⟨J ++ [p],by simpa using hj⟩
    simp only [replay,Bool.and_eq_true] at hr
    have hx := Pair.check_spec hr.1.1.2
    have hrp := cfg.rate_ok hr.1.2
    obtain ⟨ha,hj⟩ := hrp.bounds ready.prices.pos
    apply apply_tilesLow B ready hR (menu_valid_low (p::I) hs) hr.2
      (step_wide hx hx.wide hlim hrp.upper (cfg.shift p))
    have hval := view_valid cfg.n (by norm_num : (0:ℝ) ≤ 1.0005) (replay cfg H' I).1
    have hstep := (ih hprev hleft hr.1.1.1).advance ready.lattice.coeff hR
      ready.lattice.odd ready.cap hval hj
    exact (hstep.mono (mass_mono hval ha)).guards ready.endtime
      (view_step hx hlim hrp.upper hcap ready.fit _)
end
section
variable {cfg : OpeningGroup} {H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem headLow (B : Base N q b z P) (hL : 99 ≤ log N) (hgrp : 99 ≤ (cfg.H:ℝ)) (hn : 4 ≤ N)
    (ht : t ≤ log N / 2) (hr : log N ≤ cfg.H) (hr' : 2.4125*(cfg.H:ℝ)+2.3 ≤ H')
    (he : P ++ seven = J ++ opening) (hmin : 7 ≤ log N * v (P ++ seven))
    (hh : Header cfg H') :
    Covers (data N q z P) 1 t (1/cfg.K) J opening (view cfg.n 1.0005 (initial cfg H')) ∧
      Cap (data N q z P) 1 1.0005 (P ++ seven) := by
  have hcap := lattice hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  have hc : Cap (data N q z P) 1 1.0005 (P ++ seven) := by
    apply TFinite.tight hcap (by linarith only [hL])
    simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  obtain ⟨hbound,hvalid,htb,hv⟩ := hh
  have hT := tables_spec htb
  have hsmall : (zP cfg H').seed false < lim := by
    have h := (cfg.valid_spec hvalid).2.2.2.2.2.1
    change 13*cfg.H*SpectralChen.Lanes.S < lim at h
    change 2*H'*SpectralChen.Lanes.S < lim
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have hready : ReadyLow cfg N q z t P :=
    ⟨hL,hgrp,hr,ht,hcap,hc,hT,cfg.covers_range hvalid hT⟩
  have h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)) := by
    apply TFinite.initial hcap hc
    have hu := (lam_small hcap.large 1).2.1
    linarith only [hr,hr',hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
  exact ⟨executeLow B hready hsmall h₀ he (by simp)
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1,hc⟩
end
end
end
section
open SpectralChen.Lanes
open SignedReflection.Reciprocal.S09 (depth)
structure OrdinaryLow (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop where
  geo : Geometry99 N Z Y
  group : 99 ≤ (z.H:ℝ)
  price : 2.4125*(z.H:ℝ)+2.3 ≤ H'
  even : Even N
  grh : GRH
  positive : 0 < z.K
  head : Header z H'
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer N Z t z H' W
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
namespace OrdinaryLow
variable {N q b i j k H' : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : OrdinaryLow N Z Y t i j z H' W)
include h
theorem grid_pos : 0 < z.K := h.positive
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩
theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp
set_option maxHeartbeats 5000000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)
set_option maxHeartbeats 5000000 in
theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ TFinite.tS N (exp Z) q ∧
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 7 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  obtain ⟨hi,hc⟩ := TFlex.headLow hb h.geo.low h.group h.geo.hn h.half h.upper h.price
    (SpectralChen.Lanes.split hz) hmin h.head
  exact TFinite.prime_reading99 h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
    (h.transfer hb hi hc) hk
theorem index {l : ℕ} (hq : log q ≤ l*(1/(z.K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(z.K:ℝ) ≤ i/(z.K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]
set_option maxHeartbeats 5000000 in
theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-SpectralChen.Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : SpectralChen.Lanes.shift z.K q ≤ j := (SpectralChen.Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
theorem unmarked : B .first N (exp Z) * (1-(W i).2) ≤ TFinite.tS N (exp Z) 1 := by
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh
end OrdinaryLow
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result_low (h : Central3.Entry r z) (hgrp : 99 ≤ (z.H:ℝ)) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (hf : Fact N r z H') :
    OrdinaryLow N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z H' (reading r z H') := by
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Geometry99 N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,hgrp,hprice,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem amount_low (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (h : Fact N r z H')
    (ho : OrdinaryLow N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z H' (reading r z H')) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), TFinite.tS N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (debit r z H') := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (reading r z H' (r.k z-i)).1
  have hB : 0 ≤ B .first N (exp (r.iz/128)) := (B_pos hn _ _).le
  have hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((r.lower z:ℝ)/z.K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((r.upper z:ℝ)/z.K) := by
    intro p hp
    obtain ⟨hp,-⟩ := mem_filter.mp hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hp
    rw [Row.lower,Row.upper,hr.z_eq,hr.j_eq]
    exact ⟨hpr,hl,hu⟩
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (one r z H') _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
  have hsum : (∑ q ∈ s, TFinite.tS N (exp (r.iz/128)) q) ≤
      B .first N (exp (r.iz/128)) * (∑ p ∈ s, W (SpectralChen.Lanes.shift z.K p) / ((p:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    exact ho.marked q hq
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply hpay.trans
  unfold W
  simp_rw [level h]
  exact (charge_cost _ _ _ _ _ h.band.le).le
end
end TFlex
namespace TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q d : ℕ} {z u Z Y : ℝ}
private lemma low_exp_bound {x : ℝ} {a b m : ℕ}
    (hb : 0 < b) (hm : 0 < m) (ha : x = (a:ℝ)/b)
    (h : m*prec ≤ lower a b) : (m:ℝ) ≤ exp x := by
  rw [ha]
  exact (log_le_iff_le_exp (by positivity : 0 < (m:ℝ))).mp (log_bound hm hb h)
end TFinite
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_book_precise_low {L Z₀ c d : ℝ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : Z₀ ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (hl₀ : 12 ≤ L) (hz₀ : 0 ≤ Z₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0.501*(1+0.003*Z₀) ≤ c*0.738*exp Z₀)
    (hq : 0.24*L^2 ≤ d*7.38*exp (0.18*L)) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + (c+d)) := by
  intro b
  have hh := ordinary_result_low hr (hr.low.trans (ha.trans (hb.trans hr.hi))) hn he G ha hb hprice h
  have hsum := amount_low G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (reading r z H' (r.k z)).2 ≤ val (minus r z H') := by
    rw [minus,fetch_lane,reading,view_at _ _ (show r.k z < z.n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.v99Cost G hh.geo hl hz hl₀ hz₀ hc hd hp hq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_low (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.000043) := by
  rw [show (0.000043:ℝ) = 0.0000364+0.0000066 by norm_num]
  apply ordinary_book_precise_low (L:=99) (Z₀:=9.875) (c:=0.0000364) (d:=0.0000066) G he hn hk hr ha hb
    (ordinary_result_low hr (hr.low.trans (ha.trans (hb.trans hr.hi))) hn he G ha hb hprice h).geo.low hr.zmin hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.low_exp_bound (x:=9.875) (a:=9875) (b:=1000) (m:=19438)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.low_exp_bound (x:=0.18*99) (a:=1782) (b:=100) (m:=54800000)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
end TFlex
end Packets.HalfLine
namespace Reciprocal.S09
namespace TwelveCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : TwelveCell.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      (b = true → 277/3000 * log N ≤ c.Z) := by
  unfold TwelveCell.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh,h7⟩ := of_decide_eq_true hs
  have ha' : (99:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 112*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (1000:ℝ)*r.iz ≤ 100*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 99 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.10 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 106*128 := by exact_mod_cast (hsmall h).1
    have he : (299:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast (hsmall h).2
    refine ⟨by linarith only [hu,hh],?_⟩
    change 299/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
  · intro h
    have hh : (109:ℝ)*128 ≤ r.lo := by exact_mod_cast (hhigh h).1
    have he : (1000:ℝ)*r.iz ≤ 93*r.lo := by exact_mod_cast (hhigh h).2
    refine ⟨by linarith only [hl,hh],?_⟩
    change (r.iz:ℝ)/128 ≤ 0.093 * log N
    linarith only [hl,he]
  · intro h
    have he : (277:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast h7 h
    change 277/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.210 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1210:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY,h7⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d h7 hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_low (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end TwelveCell
namespace Focus
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00094 else 1.00091
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scaleLow N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : Bool) (H : ℕ) :=
  if b then ChenTent.Late.Edge12.priceCode H 8 else ChenTent.Late.Edge12.priceCode H 9
def feeAt (b : Bool) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (b : Bool) : ℝ := (if b then (1301:ℕ) else 1290)/ (1000:ℝ)
lemma feeAt_pos (b : Bool) (H : ℕ) : 0.20 ≤ feeAt b H := by
  cases b
  · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=9) (by decide)
  · simp only [feeAt,priceCode,ite_true]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=8) (by decide)
lemma fee_pos (b : Bool) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 99 ≤ log N
  limited : log N ≤ 109
  top : c.b = log N
  width : c.h = 1/64
  start : 0.091 * log N ≤ c.Z
  stop : c.Z ≤ 0.09235 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 108 ∧ 276/3000 * log N ≤ c.Z
  high : b = true → 108 ≤ log N ∧ c.Z ≤ 0.093 * log N
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  cases b
  · simp only [allowance,Bool.false_eq_true,ite_false]
    apply ChenTent.Late.Edge99.short_mass_at G c d.top d.large d.zmin
      (d.small rfl).2 hu (by norm_num) (by norm_num)
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:ℝ) ≤ ((1290:ℕ):ℝ)/1000 - 0.002) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · exact (ChenTent.Late.Edge99.short_mass G c d.top d.large d.zmin
      d.start hu).trans (by norm_num [allowance])
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H)
    (h7 : b = true → 275/3000 * log N ≤ c.Z) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := d.zmin
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos b H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scaleLow_pos G c hz N
  · rw [mul_comm]
    cases b
    · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [(d.small rfl).1]) hh c
        d.top hz (j:=9) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [(d.small rfl).2]) d.floor
    · simp only [feeAt,priceCode,ite_true]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [d.limited]) hh c
        d.top hz (j:=8) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [h7 rfl]) d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100094 else 100091
lemma m_repr (b : Bool) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997361 else 0.997337
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,(d.small rfl).1]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  cases b
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg false)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode b z.H*S ∧
    (if b then 1301 else 1290)*S ≤ 1000*z.W ∧ 99 ≤ z.H) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by exact_mod_cast hn.1
  have hw : ((if b then (1301:ℕ) else 1290):ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    cases b <;> norm_num at hw ⊢ <;> linarith only [hw]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central3.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt b z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.of_grh G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · linarith [d.top,d.ceil]
  · linarith [d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y+3.21875
    have hh := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hh
    linarith only [hg,hh,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central5.terminal z true (depth z) t).u k
def certificate5 (z : OpeningGroup) := checkTables z.K z.n && Central5.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central3.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate5 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central5.accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (h7 : b = true → 275/3000 * log N ≤ c.Z)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN h7
  have hz5 : 5 ≤ c.z := by
    unfold Cell.z
    linarith only [Real.add_one_le_exp c.Z,d.zmin]
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt b z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central5.initial z true)) :=
    Central5.reflected_plan hv htab hcert h hz5 p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central5.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos b z.H) (by norm_num) : (0:ℝ) < (feeAt b z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple99 hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (_strong : Bool) : ℕ := 9932540
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt b H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode b H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (N : ℕ) : Prop := (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hz' : c.Z ≤ Grid.stop := by linarith only [d.stop,d.limited,Grid.stop_bounds.1]
  have hv : 0.740017 ≤ V N c.z * c.Z := by
    rw [mul_comm]
    exact (Ratio.cut_value_lower hz hz').trans
      (mul_le_mul_of_nonneg_left (Grid.v_le_V hz N) (by linarith only [hz]))
  have hv' : 0.740017 ≤ V N c.z * (0.09235*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  have h₀ := mul_le_mul_of_nonneg_left
    (show log N-0.6931 ≤ 0.99365 * log N by linarith only [d.limited])
    (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
  have h₁ : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*0.99365*log N/3) := by linarith only [h,h₀]
  rw [Rows.B] at h₁
  norm_num [limitCost] at h₁
  apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
    mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1290*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 99*128 ≤ r.lo ∧ r.hi ≤ 109*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 100000*r.iz ≤ 9235*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 108*128 ∧ 276*r.hi ≤ 3000*r.iz) ∧
      (b = true → 108*128 ≤ r.lo ∧ 1000*r.iz ≤ 93*r.lo) ∧
      (b = true → 275*r.hi ≤ 3000*r.iz))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && Focus.shape b z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && Focus.shape b z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (refJob z).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
set_option maxRecDepth 65536 in
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1290*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : Focus.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      (b = true → 275/3000 * log N ≤ c.Z) := by
  unfold Focus.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh,h7⟩ := of_decide_eq_true hs
  have ha' : (99:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 109*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100000:ℝ)*r.iz ≤ 9235*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 99 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09235 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 108*128 := by exact_mod_cast (hsmall h).1
    have he : (276:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast (hsmall h).2
    refine ⟨by linarith only [hu,hh],?_⟩
    change 276/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
  · intro h
    have hh : (108:ℝ)*128 ≤ r.lo := by exact_mod_cast (hhigh h).1
    have he : (1000:ℝ)*r.iz ≤ 93*r.lo := by exact_mod_cast (hhigh h).2
    refine ⟨by linarith only [hl,hh],?_⟩
    change (r.iz:ℝ)/128 ≤ 0.093 * log N
    linarith only [hl,he]
  · intro h
    have he : (275:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast h7 h
    change 275/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.290 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1290:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY,h7⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d h7 hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_low (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end
end Focus
end Reciprocal.S09
end SignedReflection
namespace SpectralChen.Resolvent.Fine128
open MeasureTheory Set Real
def start (b : Bool) : ℕ := if b then 256 else 128
def shift (b : Bool) (i : ℕ) : ℕ := max (start (!b)) (i - 128)
def lead (b : Bool) (i : ℕ) : ℕ := if b then 0 else 384 - i
def x (i : ℕ) : ℝ := i / 128
def r : ℝ := 128/129
theorem r_pos : 0 < r := by norm_num [r]
theorem x_mono : Monotone x := by
  intro a b h
  unfold x
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem forcing (i : ℕ) :
    0.01 * exp (-2 * x i) ≤ r ^ i * r ^ i / 100 := by
  have h : exp (-(1/128)) ≤ r := by
    rw [exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/128+1)
      (add_one_le_exp (1/128))).trans (by norm_num [r])
  have h' : exp (-2 * x i) ≤ r ^ i * r ^ i := by
    have hh : exp (-(x i)) ≤ r ^ i := by
      apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h i)
      rw [← exp_nat_mul, exp_le_exp]
      unfold x
      linarith
    rw [show -2 * x i = -(x i) + -(x i) by ring,exp_add]
    exact mul_le_mul hh hh (exp_pos _).le (pow_nonneg r_pos.le _)
  linarith only [h']
structure Readings (F : Bool → ℝ → ℝ) : Prop where
  decreasing : ∀ b, AntitoneOn (F b) (Ici (x (start b)))
  integrable : ∀ b, IntegrableOn (F b) (Ioi (x (start b)))
  compact : ∃ R : ℝ, ∀ b s, R ≤ s → F b s = 0
  pos : ∀ s : ℝ, 1 ≤ s → F false s ≤
    0.01 * exp (-2*s) + (max (3-s) 0 + tail (F true) (max 2 (s-1))) / s
  neg : ∀ s : ℝ, 2 ≤ s → F true s ≤
    0.01 * exp (-2*s) + tail (F false) (s-1) / s
variable {F : Bool → ℝ → ℝ}
theorem ofReadings (h : SpectralChen.Resolvent.Readings F) : Readings F := by
  have hx (b : Bool) : x (start b) =
      SpectralChen.Resolvent.x (SpectralChen.Resolvent.start b) := by
    cases b <;> norm_num [x, start, SpectralChen.Resolvent.x, SpectralChen.Resolvent.start]
  exact ⟨fun b => by rw [hx]; exact h.decreasing b,
    fun b => by rw [hx]; exact h.integrable b, h.compact, h.pos, h.neg⟩
set_option maxHeartbeats 5000000 in
theorem Readings.grid (h : Readings F) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) ≤ r ^ i * r ^ i / 100 +
      ((lead b i : ℝ) + 128 * tail (F (!b)) (x (shift b i))) / i := by
  have hi' : 128 ≤ i := by cases b <;> simp [start] at hi <;> omega
  have hx : x (i - 128) = x i - 1 := by
    unfold x
    rw [Nat.cast_sub hi']
    norm_num
    ring
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have h32 : (128:ℝ) ≤ i := by exact_mod_cast hi'
  cases b
  · refine (h.pos _ (show 1 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : x (shift false i) = max 2 (x i - 1) := by
      unfold shift
      rw [x_mono.map_max, hx]
      norm_num [x,start]
    have hl : (lead false i : ℝ) = 128 * max (3-x i) 0 := by
      simp only [lead, Bool.false_eq_true, ↓reduceIte]
      norm_num [x]
      rcases le_total (i : ℝ) 384 with h | h
      · rw [max_eq_left (by linarith),Nat.cast_sub (show i ≤ 384 by exact_mod_cast h)]
        norm_num
        ring
      · rw [max_eq_right (by linarith),Nat.sub_eq_zero_of_le (show 384 ≤ i by exact_mod_cast h)]
        norm_num
    rw [hj,hl,Bool.not_false]
    unfold x
    apply le_of_eq
    field_simp
  · have h64 : (256:ℝ) ≤ i := by exact_mod_cast (show 256 ≤ i from hi)
    refine (h.neg _ (show 2 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : shift true i = i-128 := by
      simp [shift,start]
      change 256 ≤ i at hi
      omega
    rw [hj,hx]
    simp only [lead, ↓reduceIte, Nat.cast_zero, zero_add, Bool.not_true]
    unfold x
    apply le_of_eq
    field_simp
def weight (A : Bool → ℕ → ℝ) (b : Bool) (i : ℕ) : ℝ :=
  A b i - A b (i+1)
structure Majorant (A : Bool → ℕ → ℝ) : Prop where
  nonneg : ∀ b i, 0 ≤ A b i
  step : ∀ b i, start b ≤ i → r ^ i * r ^ i / 100 +
    ((lead b i : ℝ) + A (!b) (shift b i)) / i ≤ weight A b i
variable {A : Bool → ℕ → ℝ}
theorem Majorant.positive (a : Majorant A) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    0 < weight A b i := by
  have := r_pos
  have := a.nonneg (!b) (shift b i)
  exact lt_of_lt_of_le (by positivity) (a.step b i hi)
set_option maxHeartbeats 5000000 in
theorem Readings.integral_bound (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    128 * tail (F b) (x i) ≤ M * A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (128*R)
  obtain ⟨N,hnN,hiN⟩ : ∃ N, n ≤ N ∧ i ≤ N := ⟨max n i, le_max_left _ _,le_max_right _ _⟩
  induction hiN using Nat.decreasingInduction with
  | self =>
    have ht : R ≤ x N := by
      have h' : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N from hnN)
      unfold x
      linarith
    unfold tail
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => hR b s
      (ht.trans (le_of_lt hs))),mul_zero]
    exact mul_nonneg hm (a.nonneg _ _)
  | of_succ i _ ih =>
    have hx : x i ≤ x (i+1) := x_mono (Nat.le_succ i)
    have hf := (h.integrable b).mono_set (Ioi_subset_Ioi (x_mono hi))
    have hg := hf.mono_set (show Ioc (x i) (x (i+1)) ⊆ Ioi (x i) from fun _ ht => ht.1)
    have hcell : (∫ t in Ioc (x i) (x (i+1)), F b t) ≤
        (1 / 128) * (M * weight A b i) := by
      have hle := setIntegral_mono_on hg
        (integrableOn_const (C := M * weight A b i) measure_Ioc_lt_top.ne)
        measurableSet_Ioc (fun t ht =>
          (h.decreasing b (x_mono hi) ((x_mono hi).trans ht.1.le) ht.1.le).trans (hb b i hi))
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx),
        smul_eq_mul, show x (i+1) - x i = 1 / 128 by unfold x; push_cast; ring] at hle
      exact hle
    have hu : Ioc (x i) (x (i+1)) ∪ Ioi (x (i+1)) = Ioi (x i) := by
      rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hx]
    have ih' := ih (hi.trans (Nat.le_succ i))
    unfold tail at *
    rw [← hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg
      (hf.mono_set (Ioi_subset_Ioi hx))]
    unfold weight at hcell
    linarith only [hcell,ih']
set_option maxHeartbeats 5000000 in
theorem Readings.strict (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 1 < M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) < M * weight A b i := by
  have hm0 : 0 ≤ M := by linarith
  have hi0 : (0:ℝ) < i := by
    exact_mod_cast (show 0 < i by cases b <;> simp [start] at hi <;> omega)
  have ht := h.integral_bound a hm0 hb (show start (!b) ≤ shift b i from le_max_left _ _)
  have hl : (lead b i : ℝ) ≤ M * lead b i :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hm.le
  have hr := r_pos
  refine lt_of_le_of_lt (h.grid hi) (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (a.step b i hi) hm0))
  rw [mul_add,← mul_div_assoc M (_ + _),mul_add M]
  exact add_lt_add_of_lt_of_le (lt_mul_of_one_lt_left (by positivity) hm)
    (div_le_div_of_nonneg_right (add_le_add hl ht) hi0.le)
set_option maxHeartbeats 5000000 in
theorem Readings.bound (h : Readings F) (a : Majorant A)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) : F b (x i) ≤ weight A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (128*R)
  let S := (Finset.univ ×ˢ Finset.range (max n i + 1)).filter
    (fun p : Bool × ℕ => start p.1 ≤ p.2)
  let ratio (p : Bool × ℕ) := F p.1 (x p.2) / weight A p.1 p.2
  have hmem : (b,i) ∈ S := by simp [S,hi]
  obtain ⟨⟨c,j⟩,hp,hmax⟩ := S.exists_max_image ratio ⟨_,hmem⟩
  have hj : start c ≤ j := (Finset.mem_filter.mp hp).2
  let M := ratio (c,j)
  have hbi : F b (x i) ≤ M * weight A b i :=
    (div_le_iff₀ (a.positive hi)).mp (hmax _ hmem)
  by_cases hm : M ≤ 1
  · exact hbi.trans (mul_le_of_le_one_left (a.positive hi).le hm)
  have hm1 := lt_of_not_ge hm
  have hall : ∀ d k, start d ≤ k → F d (x k) ≤ M * weight A d k := by
    intro d k hk
    by_cases hkn : k ≤ max n i
    · apply (div_le_iff₀ (a.positive hk)).mp
      exact hmax (d,k) (by simp [S,hk]; omega)
    · have hl : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
      rw [hR d _ (by unfold x; linarith)]
      exact mul_nonneg (by linarith) (a.positive hk).le
  have hlt := h.strict a hm1 hall hj
  exact False.elim ((lt_irrefl M) ((div_lt_iff₀ (a.positive hj)).mpr hlt))
end SpectralChen.Resolvent.Fine128
namespace SignedReflection.Reciprocal.S09
namespace Finer.FinerExtend138
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨138,141,32,2257,1515967929568248,5859183115209017,6653,256,5136868199044128,14488807554⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p224 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p258:CPX p:=by
 have h:=prep p256 2
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q491:CPX q:=by
 have h:=prep q480 11
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 6 17664 0x1a4278012427700a0277012427600a42760124275
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 411 644 true block0 :=
  restart p224.ok q448.ok (by decide +kernel)
def block1:=openRows 9 17752 0x1a427f01a427e01a427d012427c0124a7c01a427b01a027a012427900a4279
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 411 644 true block1 :=
  restart p224.ok q480.ok (by decide +kernel)
def block2:=openRows 5 17928 0x1a428401a428301a428201a428101a4280
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 411 644 true block2 :=
  restart p256.ok q480.ok (by decide +kernel)
def table := (block0 ++ (block1 ++ block2))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 411 644 true table = true :=
  (b0.join (b1.join b2)).entire p258.ok q491.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end Finer.FinerExtend138
namespace Triad
namespace TriadExtend121
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨121,122,32,1953,1209937075889355,5859183115209017,5935,256,5136868199044128,58892880461⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate3 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p203:CPX p:=by
 have h:=prep p192 11
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q405:CPX q:=by
 have h:=prep q384 21
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 8 15488 0x12022e019c22d012022c011ca2c012022b00a022b012022a0120229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 356 558 true block0 :=
  restart p192.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 356 558 true table = true :=
  b0.entire p203.ok q405.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end TriadExtend121
namespace TriadExtend120
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨120,121,32,1937,1209937075889355,5859183115209017,5892,256,5136868199044128,64052597599⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate3 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p200:CPX p:=by
 have h:=prep p192 8
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q400:CPX q:=by
 have h:=prep q384 16
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 10 15360 0xa0a2900a0229019c228012022700a0227011c22600a02260120225009c225011c224
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 353 553 true block0 :=
  restart p192.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 353 553 true table = true :=
  b0.entire p200.ok q400.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end TriadExtend120
namespace TriadExtend119
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨119,120,32,1921,1208585996001144,5859183115209017,5850,256,5136868199044128,69528436928⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate3 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p197:CPX p:=by
 have h:=prep p192 5
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q395:CPX q:=by
 have h:=prep q384 11
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 15232 0xa02240120224009c223011c22300a022200a0222011ca21012022100a022000a0220009ca20009c220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 350 548 true block0 :=
  restart p192.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 350 548 true table = true :=
  b0.entire p197.ok q395.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end TriadExtend119
end Triad
end SignedReflection.Reciprocal.S09
end
