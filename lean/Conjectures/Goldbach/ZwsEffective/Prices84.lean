import Conjectures.Goldbach.ZwsAllSpectral.PartD04
import Conjectures.Goldbach.ZwsAllSpectral.PartC03
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartC07
import Conjectures.Goldbach.ZwsAllSpectral.PartC06
import Conjectures.Goldbach.ZwsAllSpectral.PartC05

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- WideCenterBills84 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet169a : Sheet :=
  ⟨84,1150,1176,28,928,3457,3520,56,lo56,hi56,
    0x377070003753f00037378000371b100036fea00036e2300036c5d00036a97000368d10003670b0003654500036380000361bb00035ff600035e3100035c6d00035aa8000358e4000357210003555d0003539a000351d70003501400034e5100034c8e00034acc0003490a0003474800034587000343c6000342040003404400033e8300033cc300033b020003394300033783000335c300033404000332450003308600032ec800032d0a00032b4c0003298e000327d0000326130003245600032299000320dd00031f2100031d6500031ba9000319ed0003183200031677000314bc000313020003114800030f8e00030dd400030c1b00030a61000308a9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified169a : sheet169a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet170a : Sheet :=
  ⟨84,1164,1201,28,1295,3521,3584,56,lo56,hi56,
    0x37dba00037bf800037a3700037875000376b4000374f2000373310003717100036fb000036df000036c2f00036a6f000368b0000366f00003653100036372000361b300035ff400035e3600035c7800035aba000358fc0003573e00035581000353c4000352070003504a00034e8d00034cd100034b15000349590003479e000345e2000344270003426c000340b100033ef700033d3c00033b82000339c90003380f000336560003349c000332e30003312b00032f7200032dba00032c0200032a4a00032893000326db000325240003236d000321b70003200000031e4a00031c9400031adf0003192900031774000315bf0003140a00031256000310a2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified170a : sheet170a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price169a (i : ℕ) := sheet169a.due i
set_option maxRecDepth 32768 in
theorem primary169a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1204/64) (hh : c.h = 28/64)
    (hd : 3457 ≤ d) (hd' : d ≤ 3520) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1150/64),
        μ q = if q≤928 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1150/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price169a (d-3457):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet169a c := by
    constructor
    · norm_num [sheet169a,hy]
    · norm_num [sheet169a,hh]
  have hx := certified169a.primary checked56 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1150/64),
      μ q = if q≤928 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet169a.z : ℝ) = 84 := by norm_num [sheet169a]
  have hk : (sheet169a.k : ℝ) = 1150 := by norm_num [sheet169a]
  rw [hz,hk] at hx
  exact hx hμ
def price170a (i : ℕ) := sheet170a.due i
set_option maxRecDepth 32768 in
theorem primary170a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1229/64) (hh : c.h = 28/64)
    (hd : 3521 ≤ d) (hd' : d ≤ 3584) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1164/64),
        μ q = if q≤1295 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1164/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price170a (d-3521):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet170a c := by
    constructor
    · norm_num [sheet170a,hy]
    · norm_num [sheet170a,hh]
  have hx := certified170a.primary checked56 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1164/64),
      μ q = if q≤1295 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet170a.z : ℝ) = 84 := by norm_num [sheet170a]
  have hk : (sheet170a.k : ℝ) = 1164 := by norm_num [sheet170a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet171a : Sheet :=
  ⟨84,1184,1223,28,1295,3585,3648,66,lo66,hi66,
    0x392f80003913800038f7900038db900038bfa00038a3b0003887c000386be000384ff000383410003818300037fc500037e0700037c4a00037a8d000378d000037713000375560003739a000371de0003702200036e6600036caa00036aef0003693400036779000365be00036403000362490003608f00035ed500035d1b00035b62000359a8000357ef000356360003547e000352c50003510d00034f5500034d9d00034be600034a2e00034877000346c000034509000343530003419d00033fe600033e3100033c7b00033ac5000339100003375b000335a7000333f20003323e0003308a00032ed600032d2200032b6f000329bb0003280800032656⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified171a : sheet171a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet172a : Sheet :=
  ⟨84,1200,1247,26,1808,3649,3712,66,lo66,hi66,
    0x3a1ca0003a00e00039e5300039c9700039adc0003992000039765000395ab000393f0000392350003907b00038ec100038d0700038b4e00038994000387db0003862200038469000382b0000380f800037f3f00037d8700037bcf00037a1800037860000376a9000374f20003733b0003718400036fcd00036e1700036c6100036aab000368f5000367400003658a000363d5000362200003606c00035eb700035d0300035b4f0003599b000357e70003563400035480000352cd0003511a00034f6800034db500034c0300034a510003489f000346ee0003453c0003438b000341da0003402900033e7900033cc800033b1800033968000337b900033609⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified172a : sheet172a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet173a : Sheet :=
  ⟨84,1194,1282,26,1808,3713,3776,66,lo66,hi66,
    0x37f3d00037d8c00037bdd00037a2d0003787d000376ce0003751f00037370000371c10003701200036e6400036cb600036b080003695a000367ac000365ff00036452000362a5000360f800035f4b00035d9f00035bf200035a460003589a000356ef0003554300035398000351ed0003504200034e9700034ced00034b4300034999000347ef000346450003449c000342f20003414900033fa000033df800033c4f00033aa7000338ff00033757000335b00003340800033261000330ba00032f1300032d6c00032bc600032a200003287a000326d40003252f00032389000321e40003203f00031e9b00031cf600031b52000319ae0003180a00031666⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified173a : sheet173a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet174a : Sheet :=
  ⟨84,1214,1304,26,2523,3777,3840,66,lo66,hi66,
    0x392180003906b00038ebe00038d1100038b64000389b70003880b0003865f000384b3000383070003815b00037faf00037e0400037c5900037aae0003790300037759000375ae000374040003725a000370b000036f0700036d5d00036bb400036a0b00036862000366b90003651100036368000361c00003601800035e7000035cc900035b220003597a000357d30003562d00035486000352e00003513900034f9300034dee00034c4800034aa3000348fd00034758000345b30003440f0003426a000340c600033f2200033d7e00033bdb00033a3700033894000336f10003354e000333ab000332090003306700032ec500032d2300032b81000329e0⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified174a : sheet174a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet175a : Sheet :=
  ⟨84,1216,1335,26,2523,3841,3904,66,lo66,hi66,
    0x37e0300037c6000037abc0003791900037776000375d3000374310003728e000370ec00036f4a00036da800036c0600036a64000368c30003672100036580000363df0003623f0003609e00035efe00035d5e00035bbe00035a1e0003587e000356df00035540000353a1000352020003506300034ec500034d2600034b88000349ea0003484d000346af0003451200034375000341d80003403b00033e9e00033d0200033b66000339ca0003382e00033692000334f70003335b000331c00003302600032e8b00032cf000032b56000329bc0003282200032689000324ef00032356000321bd0003202400031e8b00031cf300031b5a000319c20003182a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified175a : sheet175a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet176a : Sheet :=
  ⟨84,1210,1370,26,2523,3905,3968,66,lo66,hi66,
    0x35e6000035cc700035b2e00035996000357fd00035665000354cd000353350003519d0003500600034e6e00034cd700034b40000349a9000348130003467c000344e600034350000341ba0003402400033e8f00033cf900033b64000339cf0003383a000336a6000335110003337d000331e90003305500032ec100032d2e00032b9a00032a0700032874000326e20003254f000323bd0003222b0003209900031f0700031d7500031be400031a53000318c200031731000315a0000314100003127f000310ef00030f5f00030dd000030c4000030ab100030922000307930003060400030476000302e80003015a0002ffcc0002fe3e0002fcb10002fb23⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified176a : sheet176a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price171a (i : ℕ) := sheet171a.due i
set_option maxRecDepth 32768 in
theorem primary171a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1251/64) (hh : c.h = 28/64)
    (hd : 3585 ≤ d) (hd' : d ≤ 3648) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1184/64),
        μ q = if q≤1295 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1184/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price171a (d-3585):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet171a c := by
    constructor
    · norm_num [sheet171a,hy]
    · norm_num [sheet171a,hh]
  have hx := certified171a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1184/64),
      μ q = if q≤1295 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet171a.z : ℝ) = 84 := by norm_num [sheet171a]
  have hk : (sheet171a.k : ℝ) = 1184 := by norm_num [sheet171a]
  rw [hz,hk] at hx
  exact hx hμ
def price172a (i : ℕ) := sheet172a.due i
set_option maxRecDepth 32768 in
theorem primary172a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1273/64) (hh : c.h = 26/64)
    (hd : 3649 ≤ d) (hd' : d ≤ 3712) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1200/64),
        μ q = if q≤1808 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1200/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price172a (d-3649):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet172a c := by
    constructor
    · norm_num [sheet172a,hy]
    · norm_num [sheet172a,hh]
  have hx := certified172a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1200/64),
      μ q = if q≤1808 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet172a.z : ℝ) = 84 := by norm_num [sheet172a]
  have hk : (sheet172a.k : ℝ) = 1200 := by norm_num [sheet172a]
  rw [hz,hk] at hx
  exact hx hμ
def price173a (i : ℕ) := sheet173a.due i
set_option maxRecDepth 32768 in
theorem primary173a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1308/64) (hh : c.h = 26/64)
    (hd : 3713 ≤ d) (hd' : d ≤ 3776) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1194/64),
        μ q = if q≤1808 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1194/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price173a (d-3713):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet173a c := by
    constructor
    · norm_num [sheet173a,hy]
    · norm_num [sheet173a,hh]
  have hx := certified173a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1194/64),
      μ q = if q≤1808 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet173a.z : ℝ) = 84 := by norm_num [sheet173a]
  have hk : (sheet173a.k : ℝ) = 1194 := by norm_num [sheet173a]
  rw [hz,hk] at hx
  exact hx hμ
def price174a (i : ℕ) := sheet174a.due i
set_option maxRecDepth 32768 in
theorem primary174a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1330/64) (hh : c.h = 26/64)
    (hd : 3777 ≤ d) (hd' : d ≤ 3840) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1214/64),
        μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1214/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price174a (d-3777):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet174a c := by
    constructor
    · norm_num [sheet174a,hy]
    · norm_num [sheet174a,hh]
  have hx := certified174a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1214/64),
      μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet174a.z : ℝ) = 84 := by norm_num [sheet174a]
  have hk : (sheet174a.k : ℝ) = 1214 := by norm_num [sheet174a]
  rw [hz,hk] at hx
  exact hx hμ
def price175a (i : ℕ) := sheet175a.due i
set_option maxRecDepth 32768 in
theorem primary175a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1361/64) (hh : c.h = 26/64)
    (hd : 3841 ≤ d) (hd' : d ≤ 3904) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
        μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price175a (d-3841):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet175a c := by
    constructor
    · norm_num [sheet175a,hy]
    · norm_num [sheet175a,hh]
  have hx := certified175a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1216/64),
      μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet175a.z : ℝ) = 84 := by norm_num [sheet175a]
  have hk : (sheet175a.k : ℝ) = 1216 := by norm_num [sheet175a]
  rw [hz,hk] at hx
  exact hx hμ
def price176a (i : ℕ) := sheet176a.due i
set_option maxRecDepth 32768 in
theorem primary176a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1396/64) (hh : c.h = 26/64)
    (hd : 3905 ≤ d) (hd' : d ≤ 3968) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (84/16) (1210/64),
        μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (84/16) (1210/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price176a (d-3905):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet176a c := by
    constructor
    · norm_num [sheet176a,hy]
    · norm_num [sheet176a,hh]
  have hx := certified176a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (84/16) (1210/64),
      μ q = if q≤2523 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet176a.z : ℝ) = 84 := by norm_num [sheet176a]
  have hk : (sheet176a.k : ℝ) = 1210 := by norm_num [sheet176a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- WideCenterSpectrum84 -/
section
namespace ChenLoghat.Dyn
open SpectralChen.Resolvent (g)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_norm84 :
    read57 140145790390 ≤ (∏ p ∈ mask (oddList 190), (1-g p)) ∧
      (∏ p ∈ mask (oddList 190), (1-g p)) ≤ read57 140145790403 :=
  norm_cert (L:=2) (A:=190) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_inner84 :
    read57 448466529249 ≤ (∏ p ∈ mask (atomBand 7 190), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 7 190), (1-g p)) ≤ read57 448466529287 :=
  norm_cert (L:=7) (A:=190) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer169 :
    read57 771658947641 ≤ (∏ p ∈ mask (atomBand 190 928), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 928), (1-g p)) ≤ read57 771658947824 :=
  norm_cert (L:=190) (A:=928) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket169 : Ticket := ⟨383000443613,⟨⟨83129477780936607,1143153096666380270,16054014886288521953⟩,⟨175110251755003,1802446089880673,20563568159278928⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer170 :
    read57 735200780557 ≤ (∏ p ∈ mask (atomBand 190 1295), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 1295), (1-g p)) ≤ read57 735200780817 :=
  norm_cert (L:=190) (A:=1295) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket170 : Ticket := ⟨374386892994,⟨⟨131177216599074940,1848696758810891955,26557190897969653171⟩,⟨225921444896036,2430964464424541,28716928970100590⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer171 :
    read57 735200780557 ≤ (∏ p ∈ mask (atomBand 190 1295), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 1295), (1-g p)) ≤ read57 735200780817 :=
  center_outer170
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket171 : Ticket := ⟨365950077401,⟨⟨209378879616628371,3091503773060070807,46475037365854872905⟩,⟨266762448394582,3001696270932779,36967045631091044⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer172 :
    read57 702897319377 ≤ (∏ p ∈ mask (atomBand 190 1808), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 1808), (1-g p)) ≤ read57 702897319727 :=
  norm_cert (L:=190) (A:=1808) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket172 : Ticket := ⟨358286536562,⟨⟨326550981115513908,4933498384500620081,75782655201857182256⟩,⟨341693453032813,3999658974124361,50844869898640457⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer173 :
    read57 702897319377 ≤ (∏ p ∈ mask (atomBand 190 1808), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 1808), (1-g p)) ≤ read57 702897319727 :=
  center_outer172
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket173 : Ticket := ⟨350346724759,⟨⟨527343603238165776,8315614752015764399,133173255937255974098⟩,⟨406885488293931,4971747479947974,65788245020092374⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer174 :
    read57 673982484371 ≤ (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ≤ read57 673982484838 :=
  norm_cert (L:=190) (A:=2523) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket174 : Ticket := ⟨343432113436,⟨⟨814642996979396613,13126814703058782550,214596694368895374574⟩,⟨517935035893521,6557259267020431,89333005120602068⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer175 :
    read57 673982484371 ≤ (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ≤ read57 673982484838 :=
  center_outer174
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket175 : Ticket := ⟨339655222730,⟨⟨1033827813829539988,16989943115129135101,283133469071345920049⟩,⟨565823806920528,7309404627755560,101478904465617750⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_outer176 :
    read57 673982484371 ≤ (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 190 2523), (1-g p)) ≤ read57 673982484838 :=
  center_outer175
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket176 : Ticket := ⟨332914089344,⟨⟨1688610859590117271,28846090153413884578,499143696432824104895⟩,⟨678447371193919,9130408288368472,131720157809947877⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem center_spec_ok84 :
  (slotS928 true 78).check specticket169 = true ∧
  (slotS1295 true 77).check specticket170 = true ∧
  (slotS1295 true 75).check specticket171 = true ∧
  (slotS1808 true 74).check specticket172 = true ∧
  (slotS1808 true 72).check specticket173 = true ∧
  (slotS2523 true 71).check specticket174 = true ∧
  (slotS2523 true 70).check specticket175 = true ∧
  (slotS2523 true 68).check specticket176 = true := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral169 : Spectral (mask (atomBand 7 928)) specticket169.val :=
  slotS928_ok.spectral (i:=78) center_spec_ok84.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral170 : Spectral (mask (atomBand 7 1295)) specticket170.val :=
  slotS1295_ok.spectral (i:=77) center_spec_ok84.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral171 : Spectral (mask (atomBand 7 1295)) specticket171.val :=
  slotS1295_ok.spectral (i:=75) center_spec_ok84.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral172 : Spectral (mask (atomBand 7 1808)) specticket172.val :=
  slotS1808_ok.spectral (i:=74) center_spec_ok84.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral173 : Spectral (mask (atomBand 7 1808)) specticket173.val :=
  slotS1808_ok.spectral (i:=72) center_spec_ok84.2.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral174 : Spectral (mask (atomBand 7 2523)) specticket174.val :=
  slotS2523_ok.spectral (i:=71) center_spec_ok84.2.2.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral175 : Spectral (mask (atomBand 7 2523)) specticket175.val :=
  slotS2523_ok.spectral (i:=70) center_spec_ok84.2.2.2.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral176 : Spectral (mask (atomBand 7 2523)) specticket176.val :=
  slotS2523_ok.spectral (i:=68) center_spec_ok84.2.2.2.2.2.2.2
end ChenLoghat.Dyn
end
