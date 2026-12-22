import Conjectures.Goldbach.ZwsAllSpectral.High102P08

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Packets.HalfLine.TFlex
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
theorem tile0 : Tile.Verified [] ⟨0,0,18750188,1554015541,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile1 : Tile.Verified [] ⟨0,832,18750188,1432139322,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile2 : Tile.Verified [] ⟨0,1264,18750188,1368857439,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile3 : Tile.Verified [3] ⟨0,256,37500376,3074228730,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile4 : Tile.Verified [3] ⟨0,1056,37500376,2839851386,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile5 : Tile.Verified [3] ⟨0,1464,37500376,2720318941,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile6 : Tile.Verified [5,3] ⟨0,1587,75000751,5489275905,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tile7 : Tile.Verified [5,3] ⟨0,1888,75000751,5312906954,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tile8 : Tile.Verified [7,5,3] ⟨0,1946,150001501,10849733897,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tile9 : Tile.Verified [7,5,3] ⟨0,2272,150001501,10467698826,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tile10 : Tile.Verified [11,7,5,3] ⟨1,2408,282222223,19909061258,77075⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp11,logUp7,logUp5]
theorem tile11 : Tile.Verified [11,7,5,3] ⟨0,2470,300003001,21190706205,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tile12 : Tile.Verified [11,7,5,3] ⟨0,2784,300003001,20454761346,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tile13 : Tile.Verified [13,11,7,5,3] ⟨1,2592,487676768,34353714122,211755⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp13,logUp11,logUp7,logUp5]
end
section
theorem tile14 : Tile.Verified [13,11,7,5,3] ⟨1,2688,551515152,38995491613,23203⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp13,logUp11,logUp7]
theorem tile15 : Tile.Verified [13,11,7,5,3] ⟨0,2944,600006001,41698499981,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15015]
theorem tile16 : Tile.Verified [17,13,11,7,5,3] ⟨1,2792,924282829,65834185278,60913⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp17,logUp13,logUp11,logUp7]
theorem tile17 : Tile.Verified [17,13,11,7,5,3] ⟨0,3584,1200012001,80796830761,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp255255]
theorem tile18 : Tile.Verified [19,17,13,11,7,5,3] ⟨1,2912,1435893049,102307023494,116369⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile19 : Tile.Verified [19,17,13,11,7,5,3] ⟨2,3416,2092587047,146505064960,7833⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile20 : Tile.Verified [19,17,13,11,7,5,3] ⟨0,4096,2400024001,159060289788,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp4849845]
theorem tile21 : Tile.Verified [23,19,17,13,11,7,5,3] ⟨1,3040,2098473135,149046299236,181831⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile22 : Tile.Verified [23,19,17,13,11,7,5,3] ⟨2,3592,3559751238,249641971159,13462⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
end
section
theorem tile23 : Tile.Verified [23,19,17,13,11,7,5,3] ⟨2,2760,1141526187,80875302786,635601⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile24 : Tile.Verified [23,19,17,13,11,7,5,3] ⟨1,3360,2736437768,192420813965,46592⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile25 : Tile.Verified [23,19,17,13,11,7,5,3] ⟨2,3144,1744965623,122416799848,281585⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp23,logUp19,logUp17,logUp13]
theorem tile26 : Tile.Verified [29,23,19,17,13,11,7,5,3] ⟨2,2456,923815485,66109255352,1957785⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile27 : Tile.Verified [29,23,19,17,13,11,7,5,3] ⟨1,3176,2918606193,206186645309,248731⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile28 : Tile.Verified [29,23,19,17,13,11,7,5,3] ⟨2,3816,5712345784,397835298684,20473⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile29 : Tile.Verified [29,23,19,17,13,11,7,5,3] ⟨1,3488,3937034753,276025387980,71637⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile30 : Tile.Verified [29,23,19,17,13,11,7,5,3] ⟨2,3224,2182479134,152569783443,399590⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile31 : Tile.Verified [31,29,23,19,17,13,11,7,5,3] ⟨1,3248,3911207564,276253570056,324611⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
end
section
theorem tile32 : Tile.Verified [31,29,23,19,17,13,11,7,5,3] ⟨2,3968,8727287825,606221958240,29549⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile33 : Tile.Verified [31,29,23,19,17,13,11,7,5,3] ⟨2,2872,1654328403,116694294870,1016034⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile34 : Tile.Verified [31,29,23,19,17,13,11,7,5,3] ⟨1,3536,5415793671,381000080999,102170⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile35 : Tile.Verified [31,29,23,19,17,13,11,7,5,3] ⟨1,3936,7632061834,530512704163,39552⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13],[11,7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile36 : Tile.Verified [37,31,29,23,19,17,13,11,7,5,3] ⟨2,2536,1250424745,89265685254,2603101⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile37 : Tile.Verified [37,31,29,23,19,17,13,11,7,5,3] ⟨1,3352,5076870544,356999952837,399308⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile38 : Tile.Verified [37,31,29,23,19,17,13,11,7,5,3] ⟨2,3296,3124589794,218366882217,654988⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile39 : Tile.Verified [41,37,31,29,23,19,17,13,11,7,5,3] ⟨2,2960,2206460554,155086391086,1378888⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile40 : Tile.Verified [41,37,31,29,23,19,17,13,11,7,5,3] ⟨1,3672,9238041769,649452720770,167968⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
end
section
def menu : Menu
  | 0 => [⟨0,0,18750188,1554015541,0⟩,
           ⟨0,832,18750188,1432139322,0⟩,
           ⟨0,1264,18750188,1368857439,0⟩]
  | 1 => [⟨0,256,37500376,3074228730,0⟩,
           ⟨0,1056,37500376,2839851386,0⟩,
           ⟨0,1464,37500376,2720318941,0⟩]
  | 2 => [⟨0,1587,75000751,5489275905,0⟩,
           ⟨0,1888,75000751,5312906954,0⟩]
  | 3 => [⟨0,1946,150001501,10849733897,0⟩,
           ⟨0,2272,150001501,10467698826,0⟩]
  | 4 => [⟨1,2408,282222223,19909061258,77075⟩,
           ⟨0,2470,300003001,21190706205,0⟩,
           ⟨0,2784,300003001,20454761346,0⟩]
  | 5 => [⟨1,2592,487676768,34353714122,211755⟩,
           ⟨1,2688,551515152,38995491613,23203⟩,
           ⟨0,2944,600006001,41698499981,0⟩]
  | 6 => [⟨1,2792,924282829,65834185278,60913⟩,
           ⟨0,3584,1200012001,80796830761,0⟩]
  | 7 => [⟨1,2912,1435893049,102307023494,116369⟩,
           ⟨2,3416,2092587047,146505064960,7833⟩,
           ⟨0,4096,2400024001,159060289788,0⟩]
  | 8 => [⟨1,3040,2098473135,149046299236,181831⟩,
           ⟨2,3592,3559751238,249641971159,13462⟩,
           ⟨2,2760,1141526187,80875302786,635601⟩,
           ⟨1,3360,2736437768,192420813965,46592⟩,
           ⟨2,3144,1744965623,122416799848,281585⟩]
  | 9 => [⟨2,2456,923815485,66109255352,1957785⟩,
           ⟨1,3176,2918606193,206186645309,248731⟩,
           ⟨2,3816,5712345784,397835298684,20473⟩,
           ⟨1,3488,3937034753,276025387980,71637⟩,
           ⟨2,3224,2182479134,152569783443,399590⟩]
  | 10 => [⟨1,3248,3911207564,276253570056,324611⟩,
           ⟨2,3968,8727287825,606221958240,29549⟩,
           ⟨2,2872,1654328403,116694294870,1016034⟩,
           ⟨1,3536,5415793671,381000080999,102170⟩,
           ⟨1,3936,7632061834,530512704163,39552⟩]
  | 11 => [⟨2,2536,1250424745,89265685254,2603101⟩,
           ⟨1,3352,5076870544,356999952837,399308⟩,
           ⟨2,3296,3124589794,218366882217,654988⟩]
  | 12 => [⟨2,2960,2206460554,155086391086,1378888⟩,
           ⟨1,3672,9238041769,649452720770,167968⟩]
  | _ => []
set_option maxHeartbeats 5000000 in
lemma menu_check (i : ℕ) (hi : i ≤ 29) :
    ∀ m ∈ menu i, Tile.Verified (opening.drop (29-i)) m := by
  interval_cases i
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile0,tile1,tile2,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile3,tile4,tile5,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile6,tile7,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile8,tile9,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile10,tile11,tile12,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile13,tile14,tile15,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile16,tile17,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile18,tile19,tile20,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile21,tile22,tile23,tile24,tile25,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile26,tile27,tile28,tile29,tile30,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile31,tile32,tile33,tile34,tile35,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile36,tile37,tile38,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile39,tile40,by simp⟩
  all_goals simp [menu]
theorem menu_valid : Menu.Valid menu := by
  intro L hL
  have hn : L.length ≤ 29 := hL.length_le
  have he : opening.drop (29-L.length) = L := by
    change opening.drop (opening.length - L.length) = L
    obtain ⟨J,hj⟩ := hL
    rw [←hj,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have ht := menu_check L.length hn
  rw [he] at ht
  exact ht
end
section
open SpectralChen.Lanes
section
variable {cfg : OpeningGroup} {X : Pair} {H' : ℕ} {Z : ℝ}
def zP (cfg : OpeningGroup) (H' : ℕ) : OpeningGroup := {cfg with H := H'}
def spend (cfg : OpeningGroup) (M : List Tile) (X : Pair) : Pair :=
  M.foldl (fun Z m => m.paint cfg Z) X
def useAt (cfg : OpeningGroup) (i : ℕ) := (menu i).all (fun m => m.applies cfg)
def replay (cfg : OpeningGroup) (H' : ℕ) : List ℕ → Pair × Bool
  | [] =>
    (spend cfg (menu 0) (SpectralChen.Lanes.start cfg.n (OpeningGroup.capInt false)
      ((zP cfg H').seed false)), useAt cfg 0)
  | p::I =>
    let R := replay cfg H' I
    (spend cfg (menu (p::I).length) (cfg.next false p R.1),
      R.2 && R.1.check cfg.n && cfg.checkRate p && useAt cfg (p::I).length)
def initial (cfg : OpeningGroup) (H' : ℕ) := (replay cfg H' opening).1
def verified (cfg : OpeningGroup) (H' : ℕ) :=
  ((replay cfg H' opening).2 && (initial cfg H').check cfg.n) &&
    antiCheck cfg.n (initial cfg H')
def Header (cfg : OpeningGroup) (H' : ℕ) : Prop :=
  H' ≤ 6*cfg.H ∧ cfg.valid = true ∧ checkTables cfg.K cfg.n = true ∧ verified cfg H' = true
structure Ready (cfg : OpeningGroup) (N q : ℕ) (z t : ℝ) (P : List ℕ) : Prop where
  low : 106 ≤ log N
  high : log N ≤ cfg.H
  half : t ≤ log N/2
  lattice : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven)
  cap : Cap (data N q z P) 1 1.0005 (P ++ seven)
  prices : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n)
  fit : ∀ k : ℕ, k*(1/(cfg.K:ℝ)) ≤ cfg.H/2 → k < cfg.n
lemma Ready.endtime (h : Ready cfg N q z t P) : t ≤ (cfg.H:ℝ)/2 :=
  h.half.trans (by linarith only [h.high])
set_option maxHeartbeats 5000000 in
theorem apply_tiles (B : Base N q b z P) (ready : Ready cfg N q z t P)
    (hR : P ++ seven = K ++ I) {M : List Tile}
    (hv : ∀ m ∈ M, Tile.Verified I m)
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
    have hᵥ := Tile.apply_price (hv _ List.mem_cons_self) B ready.low ready.high ready.lattice
      hR ha hact ready.half (by positivity) hf (Tile.gate_le ready.prices.pos hg)
    exact hᵥ.mono (Tile.prices ready.prices (ready.low.trans ready.high) hm.1 hi)
set_option maxHeartbeats 5000000 in
theorem execute (B : Base N q b z P) (ready : Ready cfg N q z t P)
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
    apply apply_tiles B ready hR (menu_valid [] hs) hr hx.wide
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
    apply apply_tiles B ready hR (menu_valid (p::I) hs) hr.2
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
theorem head (B : Base N q b z P) (hL : 106 ≤ log N) (hn : 4 ≤ N)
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
  have hready : Ready cfg N q z t P :=
    ⟨hL,hr,ht,hcap,hc,hT,cfg.covers_range hvalid hT⟩
  have h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)) := by
    apply TFinite.initial hcap hc
    have hu := (lam_small hcap.large 1).2.1
    linarith only [hr,hr',hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
  exact ⟨execute B hready hsmall h₀ he (by simp)
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1,hc⟩
end
end
end
section
open SpectralChen.Lanes
open SignedReflection.Reciprocal.S09 (depth)
def accept (z : OpeningGroup) (H' d R : ℕ) :=
  validStream z.n (OpeningGroup.capInt false) d z.K (initial z H') (lengthTo z.K R)
def one (r : Row) (z : OpeningGroup) (H' : ℕ) :=
  finish z.n (OpeningGroup.capInt false) (depth z) z.K (initial z H') (r.lower z)
def reading (r : Row) (z : OpeningGroup) (H' : ℕ) :=
  view z.n 1.0005 (one r z H')
def minus (r : Row) (z : OpeningGroup) (H' : ℕ) :=
  fetch (one r z H').d (r.k z)
def debit (r : Row) (z : OpeningGroup) (H' : ℕ) :=
  charge z.K (one r z H').u (r.k z) (r.lower z) (r.upper z)
def Transfer (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop :=
  ∀ {q b : ℕ}, Base N q b (exp Z) (P Z) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 (initial z H')) →
    Cap (data N q (exp Z) (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W
structure Fact (N : ℕ) (r : Row) (z : OpeningGroup) (H' : ℕ) : Prop where
  head : Header z H'
  transfer : Transfer N (r.iz/128) (r.lo/256) z H' (reading r z H')
  band : r.lower z < r.upper z
  fits : r.k z < z.n
  anti : antiCheck z.n (one r z H') = true
structure Ordinary (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop where
  geo : Corrections.Geometry N Z Y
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
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.S09 (depth)
variable {z : OpeningGroup} {r : Row} {R N H' : ℕ}
theorem verified_header (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : verified z H' = true) : Header z H' :=
  ⟨hbound,hvalid,ht,hv⟩
set_option maxHeartbeats 5000000 in
theorem verified_transfer (G : GRH) (hv : verified z H' = true)
    (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hf : r.k z < z.n) :
    Transfer N (r.iz/128) (r.lo/256) z H' (reading r z H') := by
  intro q b _ h₀ hc
  have hK := hr.hk
  have he : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := hr.z_eq.symm
  have hZ := hr.zmin
  have hR : firstBin z.K ≤ r.lower z := by
    have hz : (153:ℝ)/32 ≤ (r.lower z:ℝ)/z.K := by linarith only [he,hZ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hz
    have hh : z.K*153 ≤ r.lower z*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
    unfold firstBin
    exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
  have hmax : ∀ k : ℕ, k*(1/(z.K:ℝ)) ≤ (r.lo:ℝ)/128/2 → k < z.n := by
    intro k h
    have hk' : (k:ℝ)/z.K ≤ (r.k z:ℝ)/z.K := by
      change (k:ℝ)/z.K ≤ (↑(r.lo*z.K/256:ℕ):ℝ)/z.K
      rw [hr.i_eq]
      rw [←div_eq_mul_one_div] at h
      linarith only [h]
    have hle : k ≤ r.k z := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hk'
    exact hle.trans_lt hf
  have hce : OpeningGroup.capInt false < lim := by decide
  have hL : (0:ℝ) ≤ 1.0005 := by norm_num
  have hlen : lengthTo z.K (r.lower z) ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le false) hmax hR ha hlen hp
  have hodd : ∀ p ∈ P (r.iz/128) ++ seven, 3 ≤ p := fun _ h =>
    ((Grid.mem_P_seven hZ).mp h).2.1
  have hanti := anti_spec hL (Bool.and_eq_true _ _ |>.mp hv).2
  have h' := Covers.guarded (J:=[]) (B:=outerList (r.iz/128)) h₀ (by norm_num)
    (SpectralChen.Lanes.split hZ) hodd hc (view_valid _ hL _) hanti
    (fun p _ => shift_time hK p) (shift_sorted hZ _) hguard
    (transport_mass G hk hK hZ he hR) (by positivity) (by linarith)
  rw [← SpectralChen.Lanes.split hZ] at h'
  exact h'
theorem verified_fact (G : GRH) (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : verified z H' = true) (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hb : r.lower z < r.upper z)
    (hf : r.k z < z.n) (hi : antiCheck z.n (one r z H') = true) : Fact N r z H' :=
  ⟨verified_header hbound hvalid ht hv,verified_transfer G hv ha hl hp hk hr hf,hb,hf,hi⟩
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
namespace Ordinary
variable {N q b i j k H' : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary N Z Y t i j z H' W)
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
  obtain ⟨hi,hc⟩ := TFlex.head hb h.geo.low h.geo.hn h.half h.upper h.price
    (SpectralChen.Lanes.split hz) hmin h.head
  exact prime_reading h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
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
end Ordinary
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result (h : Entry r z) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (hf : Fact N r z H') :
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z H' (reading r z H') := by
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Corrections.Geometry N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,hprice,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
theorem level (h : Fact N r z H') (i : ℕ) :
    (reading r z H' (r.k z-i)).1 = val (lane (one r z H').u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))
set_option maxHeartbeats 5000000 in
theorem amount (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (h : Fact N r z H')
    (ho : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z H' (reading r z H')) :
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
end SignedReflection.Packets.HalfLine.TFlex
section
open SignedReflection.Reciprocal.S09.Near (tr)
section
noncomputable section
namespace SignedReflection.Reciprocal.S09.Deep
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
def Adequate (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ {c : Cell} {ξ : ℝ}, Scene N c ξ → c.b ≤ z.H →
    ∃ u : ℝ, Rate c z.H u ∧ u*val z.m ≤ 0.28020
theorem adequate_low (hn : 80000*z.m ≤ 28020*S) : Adequate N z := by
  intro c ξ d h
  have hl := d.large
  have hs := d.top
  refine ⟨0.8,Rate.wide (by linarith only [h,hs,hl]) ?_,?_⟩
  · refine c.tight_low_T5_strong ChenTent.lines.complete d.width ?_ ?_ ?_
    · unfold Cell.lo; linarith [d.floor]
    · unfold Cell.U; linarith [d.ceil,d.stop]
    · unfold Cell.hi Cell.U Cell.lo; linarith [d.floor,d.width,d.start]
  · have he : (80000:ℝ)*z.m ≤ 28020*S := by exact_mod_cast hn
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma foundation (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) 0.1 0.28020 := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ (by norm_num) (by norm_num)
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    linarith only [e.gap,d.top,hu,hy]
end Scene
set_option maxHeartbeats 5000000 in
theorem adjusted {R : ℕ} (G : GRH) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hpay : Adequate N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      1.00295*0.28020*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := by linarith only [d.large,d.early]
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hz : 12 ≤ c.Z := by linarith only [d.large,d.start]
  have h := d.input G
  have p := d.foundation G e hl hu hy hS
  obtain ⟨u,hr,hM⟩ := hpay d p.height
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (S09.scale12 N c)) (0.28020/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    deep_reflected_head h p d.large hr e.hm hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (by norm_num : (0:ℝ) < 0.28020/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.deep_triple_bound hn d.large d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (S09.scale12_ratio G c hz hξ (by norm_num) (val_nonneg _) N)
end SignedReflection.Reciprocal.S09.Deep
end
end
end
namespace SignedReflection.Reciprocal.S09.Deep
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def limitCost (strong : Bool) : ℕ := if strong then 9933000 else 9994400
def paid (D X A Z K T : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*100295*28020*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T b = true) :
    val D + units X / 2 +
      1.00295*0.28020*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*100295*28020*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00008)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*log N/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := by linarith only [d.start,d.large]
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  have hv' : 0.738 ≤ V N c.z * (0.09*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    rw [Rows.B] at h
    norm_num [limitCost] at h
    apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
      mul_le_mul_of_nonneg_right h hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) &&
  z.valid && z.certificate && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && accept z true (depth z) R
def shape (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 135*128 ≤ r.lo ∧ r.hi ≤ 180*128 ∧ 89*r.hi ≤ 1000*r.iz ∧ 100*r.iz ≤ 9*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && Deep.shape z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r z && Deep.shape z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (job z true).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.Deep
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real
set_option maxHeartbeats 5000000 in
private theorem product_lower11 {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]
set_option maxHeartbeats 5000000 in
theorem omitted_product11 {m : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hz : 11 ≤ Z) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (17*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    0.99971 ≤ ∏ p ∈ S, (1-g p) := by
  have hsub : S ⊆ m.primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 hm.ne'
  have hd : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun t : ℕ => t) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcnt : exp (S.card * Z) ≤ exp (17 * Z) := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le) (fun p h => (hp p h).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hb
  have hcard := le_of_mul_le_mul_right (exp_le_exp.mp hcnt) (by linarith : 0 < Z)
  have hex : 59000 + 1 ≤ exp Z := by
    have he : (2.718:ℝ)^11 ≤ exp Z := by
      apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
        (by linarith only [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 11)
      rw [←exp_nat_mul]
      apply exp_le_exp.mpr
      push_cast
      linarith only [hz]
    apply le_trans _ he
    norm_num
  exact le_trans (by linarith only [hcard])
    (product_lower11 (r:=59000) (by norm_num) (fun p h => hex.trans (hp p h).2.2.le))
set_option maxHeartbeats 5000000 in
theorem reflected_survival11 {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 11 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.00030 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hm : 0.99971 ≤ ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hq' : a.1 ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    have hN : 0 < N := by omega
    have hn : (N:ℝ) ≤ exp c.b := (log_le_iff_le_exp (by positivity)).mp hl
    have hh : (a.1:ℝ) ≤ exp (c.b-2*c.Y) := (Nat.cast_le.mpr hq').trans
      (Nat.floor_le (exp_pos _).le)
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (17*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product11 hz (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hmul : 1 ≤ 1.00030 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]
end SpectralChen.Resolvent.Finite
namespace ChenTent.Cut
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def est (i : ℕ) := logval 1000 (2000-num i) + up D 10000000
def steps (i : ℕ) := min 36000 (1000000*D / ((2000-num i)*est i))
def coeff (H i : ℕ) := H*1000120 + 416882 - 636*steps i
def bare (i : ℕ) := up (est i*3000) (3000-num (i+1))
def raw (H i : ℕ) := coeff H i * bare i
def cost (H i : ℕ) := raw H i * logval (num i) (num (i+1))
def rate (H i : ℕ) : ℝ := raw H i / ((H:ℝ)*1000000*D)
def charge (H i : ℕ) : ℝ := cost H i / ((H:ℝ)*1000000*D^2)
def unit (L : ℝ) (q : ℕ) :=
  (log ((B L q - L/3)/(L/3)) + 1/10000000) * L / B L q / q
def fits (H P : ℕ) : Bool :=
  (List.range 733).all (fun i => decide
    (1000 ≤ steps i ∧ steps i ≤ 36000 ∧ steps i*((2000-num i)*est i) ≤ 1000000*D ∧
     636*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i)) &&
    decide (((List.range 733).map (cost H)).sum + raw H 0 * up D 500 ≤ P*H*D^2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem low : fits 45 551418 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem high : fits 54 553267 = true := by decide +kernel
end
section
lemma valid (hf : fits H P = true) (hi : i < 733) :
    1000 ≤ steps i ∧ steps i ≤ 36000 ∧ steps i*((2000-num i)*est i) ≤ 1000000*D ∧
    636*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i := by
  simp only [fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hf
  exact hf.1 i hi
lemma rate_pos (H i : ℕ) : 0 ≤ rate H i := by unfold rate; positivity
lemma rates (hf : fits H P = true) (hi : i < 733) : rate H (i+1) ≤ rate H i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (valid hf hi).2.2.2.2) (by positivity)
lemma raw_init (H : ℕ) : rate H 0 * 0.002 ≤
    ((raw H 0 * up D 500 : ℕ):ℝ) / ((H:ℝ)*1000000*D^2) := by
  have hu := up_bound (a:=D) (b:=500) (by norm_num)
  have hp : 0.002 ≤ (up D 500:ℝ)/D := by
    rw [le_div_iff₀ D_pos]
    push_cast at hu
    linarith only [hu]
  refine (mul_le_mul_of_nonneg_left hp (rate_pos H 0)).trans_eq ?_
  rw [rate,div_mul_div_comm,Nat.cast_mul,pow_two,mul_assoc ((H:ℝ)*1000000)]
lemma price (hf : fits H P = true) (hh : 0 < H) :
    rate H 0 * 0.002 + ∑ i ∈ range 733, charge H i ≤ (P:ℝ)/1000000 := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hs := hf.2
  have he : ∑ i ∈ range 733, charge H i =
      (((List.range 733).map (cost H)).sum:ℝ) / ((H:ℝ)*1000000*D^2) :=
    Medium.eq_cost_any (cost H) _ _
  rw [he, add_comm]
  apply le_trans (add_le_add le_rfl (raw_init H))
  rw [←add_div,←Nat.cast_add]
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  push_cast
  have h := D_pos
  exact le_of_eq (by field_simp)
theorem inc (i : ℕ) (hL : 111 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem delta (H : ℕ) (hL : 111 ≤ L) (i : ℕ) :
    rate H i * (log (edge L (i+1)/(0.089*L)) - log (edge L i/(0.089*L))) ≤ charge H i := by
  have h0 : 0 < L := by linarith
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos H i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two,mul_assoc ((H:ℝ)*1000000)]
end
end ChenTent.Cut
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
def scale11 (N : ℕ) (c : Cell) := 1.00030*V N c.z/v (P c.Z ++ seven)
lemma scale11_pos (G : GRH) (c : Cell) (hz : 11 ≤ c.Z) (N : ℕ) :
    1 ≤ scale11 N c := by
  have hc : 9.875 ≤ c.Z := by linarith
  rw [scale11,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
set_option maxHeartbeats 5000000 in
theorem scale_relative_cut (G : GRH) (c : Cell) (hz : 11 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) {a b e : ℝ}
    (hb : 0 ≤ b) (h : a ≤ b * (1-e))
    (h₁ : (1-e)*Ratio.value ξ ≤ Ratio.value c.Z) :
    a*V N c.z/v (P c.Z ++ seven) * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      b*M*c.Z/ξ*(1+A) := by
  have hξ : 0 < ξ := by linarith
  have hv := V_pos N c.z
  have hw := vpos G (by linarith : 9.875 ≤ c.Z)
  have hy := Ratio.value_pos G (by linarith : 13 ≤ ξ)
  have hv' : a*Ratio.value ξ ≤ b*Ratio.value c.Z := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_right h hy.le]
  have hr : a*(v (P ξ ++ seven) / v (P c.Z ++ seven)) ≤ b*c.Z/ξ := by
    rw [Ratio.value,Ratio.value] at hv'
    rw [←mul_div_assoc,div_le_div_iff₀ hw hξ]
    linarith only [hv']
  calc
    _ = (a*(v (P ξ ++ seven) / v (P c.Z ++ seven)))*M*(1+A) := by field_simp
    _ ≤ (b*c.Z/ξ)*M*(1+A) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr hm) (by positivity)
    _ = _ := by ring
theorem scale11_ratio (G : GRH) (c : Cell) (hz : 11 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale11 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00522*M*c.Z/ξ*(1+A) :=
  scale_relative_cut (a:=1.00030) (b:=1.00522) (e:=0.00488)
    G c hz hx hm ha N (by norm_num) (by norm_num) (Ratio.ratio11 G hz hx)
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Cut
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (w : ℕ → ℝ) (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, w p
def spare (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.089*L)) + 0.002 - mass L S i
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_pos (g : GRH) (hL : 111 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (i : ℕ) : 0 ≤ spare L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 9.875 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by
    rw [← start]
    exact monotone_nat_of_le_succ (fun k => inc k hL) (Nat.zero_le _)
  have hh := SignedReflection.Reciprocal.S09.t2_grid g hu hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh]
variable {w : ℕ → ℝ}
def Local (L : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) (H : ℕ) : Prop :=
  ∀ q ∈ S, ∀ i < 733, edge L i < log q → log q ≤ edge L (i+1) →
    w q ≤ rate H i * (1/(q:ℝ))
lemma box_sum (hw : Local L S w H) (hL : 111 ≤ L) (hi : i < 733) :
    target w L S (i+1) - target w L S i ≤ rate H i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q hmem
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using hw q hmem i hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
set_option maxHeartbeats 5000000 in
lemma grid_step (hw : Local L S w H) (hf : fits H P = true) (g : GRH) (hL : 111 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (k : ℕ) (hk : k ≤ 733) :
    target w L S k + rate H k * spare L S k ≤
      rate H 0 * 0.002 + ∑ i ∈ range k, charge H i := by
  induction k with
  | zero =>
    have he : under L S 0 = ∅ := by
      rw [under,start]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.089 * L ≠ 0 := by linarith
    simp [target,spare,mass,he,start,div_self hh]
  | succ k ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi) (spare_pos g hL hs (k+1))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hw hL hi,delta H hL k]
set_option maxHeartbeats 5000000 in
theorem grid (hw : Local L S w H) (hf : fits H P = true) (g : GRH) (hL : 111 ≤ L)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, w q ≤ rate H 0 * 0.002 + ∑ i ∈ range 733, charge H i := by
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := grid_step hw hf g hL hr 733 le_rfl
  have h := (le_add_of_nonneg_right (mul_nonneg (rate_pos H _) (spare_pos g hL hr 733))).trans hm
  rwa [target,htt] at h
end Cut
namespace Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale)
variable {a b d k E : ℝ}
set_option maxHeartbeats 5000000 in
lemma cut_variable (hE : 0 ≤ E) (ht2 : T2 a E)
    (ha : 36 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 36) (hc : k*(b/a)*(log (b/a)+E) ≤ 1)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ p ∈ cut S b d, 1/(p:ℝ)) ≤ (1-d*k/a)*(log (b/a)+E) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  by_cases h : a ≤ b-d
  · have ht : 0 < b-d := by linarith
    have h₁ : d*k/a * (log (b/a)+E) ≤ d/b := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ ha' hb']
      have h₂ := mul_le_mul_of_nonneg_left hc hd
      field_simp at h₂
      linarith only [h₂]
    have h₀ := log_le_sub_one_of_pos (div_pos ht hb')
    rw [log_div ht.ne' hb'.ne',sub_div,div_self hb'.ne'] at h₀
    have he : log ((b-d)/a) = log (b/a)+(log (b-d)-log b) := by
      rw [log_div ht.ne' ha'.ne',log_div hb'.ne' ha'.ne']
      ring
    apply le_trans _ (by linarith only [he,h₁,h₀] :
      log ((b-d)/a)+E ≤ (1-d*k/a)*(log (b/a)+E))
    apply ht2 h
    intro p hp
    obtain ⟨hp,h'⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp'⟩ := hs p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    exact ⟨hpr,(le_log_iff_exp_le hp₀).mp hp'.le,(log_le_iff_le_exp hp₀).mp h'⟩
  have ht : cut S b d = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun p hp hl => h ((hs p hp).2.le.trans hl)
  rw [ht,sum_empty]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one ha').mpr
    ((mul_le_of_le_one_left hk hd').trans (hk'.trans ha)))) (log_posE hE ha hab)
def priceAt (a k : ℝ) := 1.00012+(0.416882-0.636*k)/a
lemma balance_variable (ha : 36 ≤ a) (hu : a ≤ 60) (hk : 0 ≤ k) :
    (full a - 0.8425)*(1-0.9807*k/a) + (0.8425-0.4204)*(1-0.693*k/a) +
      (0.4204-0.084)*(1-0.4698*k/a) + 0.084*(1-0.2876*k/a) ≤ priceAt a k := by
  have h : 0 < a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (full_lower ha hu) (show 0 ≤ k/a by positivity)
  apply le_trans (b:=full a-0.636*k/a)
  · simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁,show 0 ≤ k*a⁻¹ by positivity]
  exact le_of_eq (by unfold full priceAt; ring)
set_option maxHeartbeats 5000000 in
theorem four_variable (hE : 0 ≤ E) (ht2 : T2 a E)
    (ha : 36 ≤ a) (hu : a ≤ 60) (hb : a ≤ b)
    (hk : 0 ≤ k) (hk' : k ≤ 36) (hc : k*(b/a)*(log (b/a)+E) ≤ 1)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ r ∈ S, four a b r) ≤ priceAt a k * (log (b/a)+E) := by
  have h₁ := cut_variable (d:=0.9807) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₂ := cut_variable (d:=0.693) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₃ := cut_variable (d:=0.4698) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₄ := cut_variable (d:=0.2876) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ full a-0.8425 by linarith only [full_lower ha hu]))
    (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 0.8425-0.4204 by norm_num)))
    (mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 0.4204-0.084 by norm_num)))
    (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 0.084 by norm_num))
  unfold cut at h
  rw [mul_sum,mul_sum,mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,sum_filter] at h
  unfold four
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (balance_variable ha hu hk) (log_posE hE ha hb)]
end Late.Core.Chord
namespace Cut
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
open ChenTent.Late.Core.Chord (priceAt)
def saving (i : ℕ) := (steps i:ℝ)/1000
set_option maxHeartbeats 5000000 in
lemma fee (hf : fits H P = true) (hi : i < 733) {u : ℝ}
    (hu : 36 ≤ u) (hmax : u ≤ H) :
    0 ≤ saving i ∧ saving i ≤ 36 ∧ priceAt u (saving i) ≤ (coeff H i:ℝ)/(H*1000000) := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := valid hf hi
  have ht : (1000:ℝ) ≤ steps i := by exact_mod_cast h₁
  have ht' : (steps i:ℝ) ≤ 36000 := by exact_mod_cast h₂
  have h : 0 < (H:ℝ) := by linarith
  have h' : 0 < u := by linarith
  unfold saving priceAt
  refine ⟨by positivity, by linarith, ?_⟩
  rw [coeff, Nat.cast_sub h₃]
  push_cast
  apply le_trans (b:=1.00012 + (0.416882 - 0.636*((steps i:ℝ)/1000))/H)
  · apply add_le_add le_rfl
    rw [div_le_div_iff₀ h' h]
    exact mul_le_mul_of_nonpos_left hmax (by linarith)
  exact le_of_eq (by field_simp; ring)
set_option maxHeartbeats 5000000 in
lemma cap (hf : fits H P = true) (hi : i < 733) {x : ℝ} (hx : 0 < x)
    (ht : x ≤ (↑(2000-num i:ℕ):ℝ)/1000) (he : log x+1/10000000 ≤ (est i:ℝ)/D) :
    saving i * x * (log x + 1/10000000) ≤ 1 := by
  have h : (steps i:ℝ) * ((↑(2000-num i:ℕ):ℝ)*est i) ≤ 1000000*D := by
    exact_mod_cast (valid hf hi).2.2.1
  unfold saving
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ (steps i:ℝ)/1000 by positivity)) (show (0:ℝ) ≤ (est i:ℝ)/D by positivity))
  have hp := D_pos
  field_simp
  linarith only [h]
set_option maxHeartbeats 5000000 in
lemma box (hf : fits H P = true) (ha : 36 ≤ L/3) (hmax : L/3 ≤ H) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    saving i*((B L q-L/3)/(L/3))*(log ((B L q-L/3)/(L/3))+1/10000000) ≤ 1 ∧
    priceAt (L/3) (saving i) * unit L q ≤ rate H i * (1/(q:ℝ)) := by
  have hn : num i ≤ 999 := by unfold num; omega
  have hn' : num (i+1) ≤ 1000 := by unfold num; omega
  have h0 : 0 < L := by linarith
  have h₁ : 0 < L/3 := by linarith
  have hx : (num (i+1):ℝ) ≤ 1000 := by exact_mod_cast hn'
  have hq : log q ≤ L/3 := by
    unfold edge at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx h0.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - L/3)/(L/3) ≤ (↑(2000-num i:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub (show num i ≤ 2000 by omega),Nat.cast_ofNat,div_le_div_iff₀ h₁ (by norm_num)]
    unfold B
    unfold edge at hl
    linarith only [hl]
  have hp : 0 < (B L q - L/3)/(L/3) := div_pos (by unfold B; linarith) h₁
  have hg : log ((B L q - L/3)/(L/3)) ≤ (logval 1000 (2000-num i):ℝ)/D := by
    apply (log_le_log hp ht).trans
    simpa using logval_bound (a:=1000) (b:=2000-num i) (by decide) (by omega)
  have hd : (1:ℝ)/10000000 ≤ (up D 10000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=10000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have he : log ((B L q - L/3)/(L/3)) + 1/10000000 ≤ (est i:ℝ)/D := by
    rw [est,Nat.cast_add,add_div]
    exact add_le_add hg hd
  refine ⟨cap hf hi hp ht he, ?_⟩
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 10000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (bare i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/10000000) * 3000 ≤
      ((bare i:ℝ)/D) * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ (bare i:ℝ)/D := by positivity
  have hw : unit L q ≤ (bare i:ℝ)/D * (1/(q:ℝ)) := by
    unfold unit
    rw [←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
  have hunit : 0 ≤ unit L q := by
    have hh : 1 ≤ (B L q - L/3)/(L/3) := (one_le_div h₁).mpr (by unfold B; linarith)
    have := log_nonneg hh
    unfold unit
    positivity
  refine (mul_le_mul_of_nonneg_right (fee hf hi ha hmax).2.2 hunit).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [←mul_assoc,div_mul_div_comm,rate,raw,Nat.cast_mul]
end Cut
end ChenTent
namespace SignedReflection.Reciprocal.S09
namespace Adjust.SharpExtend216
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨216,227,32,3633,2135456823311508,6305039478318696,8294,256,5328730941332315,587604215⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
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
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p480:CPX p:=by
 have h:=prep p448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p494:CPX p:=by
 have h:=prep p480 14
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
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q768 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q864:CPX q:=by
 have h:=prep q832 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q864 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q928:CPX q:=by
 have h:=prep q896 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q933:CPX q:=by
 have h:=prep q928 5
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 4 27648 0x6804150700410060040c0600408
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 647 1086 true block0 :=
  restart p448.ok q864.ok (by decide +kernel)
def block1:=openRows 2 28056 0x78041e0700419
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 647 1086 true block1 :=
  restart p448.ok q896.ok (by decide +kernel)
def block2:=openRows 5 28288 0x8804380880c33088042d08004280780423
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 647 1086 true block2 :=
  restart p480.ok q896.ok (by decide +kernel)
def block3:=openRows 1 28944 0x70043e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 647 1086 true block3 :=
  restart p480.ok q928.ok (by decide +kernel)
def table := ((block0 ++ block1) ++ (block2 ++ block3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 647 1086 true table = true :=
  ((b0.join b1).join (b2.join b3)).entire p494.ok q933.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Adjust.SharpExtend216
namespace Core.CoreExtend180
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨180,185,32,2961,2128701423870452,6305039478318696,7372,256,5328730941332315,3557576605⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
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
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p374:CPX p:=by
 have h:=prep p352 22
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
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q672:CPX q:=by
 have h:=prep q640 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q672 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q720:CPX q:=by
 have h:=prep q704 16
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 17 23040 0x18035801003570080357018035601003550080355010035401003530100b530100352008035200803520080b51008035101003500080350010034f
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 527 873 true block0 :=
  restart p352.ok q672.ok (by decide +kernel)
def block1:=openRows 15 23272 0x1803690280367020036602803640180363018036202003610180360018035f018035e018035d018035c018035b018035a0180359
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 527 873 true block1 :=
  restart p352.ok q704.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 527 873 true table = true :=
  (b0.join b1).entire p374.ok q720.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Core.CoreExtend180
end SignedReflection.Reciprocal.S09
end
