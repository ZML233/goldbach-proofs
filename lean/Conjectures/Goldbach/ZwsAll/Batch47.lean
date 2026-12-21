import Conjectures.Goldbach.ZwsAll.Batch43
import Conjectures.Goldbach.ZwsAll.Batch45
import Conjectures.Goldbach.ZwsAll.Batch01
import Conjectures.Goldbach.ZwsAll.Batch42
import Conjectures.Goldbach.ZwsAll.Batch46
import Conjectures.Goldbach.ZwsAll.Batch44
import Conjectures.Goldbach.ZwsAll.Batch39

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedEarlyTable -/
section
namespace SpectralChen.Resolvent.Finite.Early

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch0 : List Row := [
  ⟨224,75,1096,1131,108,705401858,189,14063685410,2630766309⟩,
  ⟨225,76,1131,1167,115,524473779,192,14600959551,2589412024⟩,
  ⟨226,76,1167,1204,115,557376158,197,14447147966,2567483084⟩,
  ⟨227,77,1204,1242,123,591335751,203,14298648689,2546515336⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch0_verified : batch0.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch4 : List Row := [
  ⟨228,77,1242,1282,123,626157281,207,14155345604,2526487772⟩,
  ⟨229,77,1282,1322,123,662153152,216,14013678085,2506756123⟩,
  ⟨230,78,1322,1364,130,667136116,218,14178412076,2481357791⟩,
  ⟨231,78,1364,1408,130,704253230,222,14035048780,2463462069⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch4_verified : batch4.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch8 : List Row := [
  ⟨232,78,1408,1452,130,742200810,230,13891165188,2445955353⟩,
  ⟨233,79,1452,1498,139,677135652,238,14592389350,2410616203⟩,
  ⟨234,79,1498,1546,139,714003574,285,14442558452,2394825123⟩,
  ⟨235,79,1546,1595,139,751810995,334,14294922174,2379464916⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch8_verified : batch8.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch12 : List Row := [
  ⟨236,80,1595,1646,148,724453547,385,14150655168,2350425316⟩,
  ⟨237,80,1646,1698,148,762367386,437,14009415134,2329578215⟩,
  ⟨238,80,1698,1752,148,801360165,491,13870350101,2309814476⟩,
  ⟨239,81,1752,1808,157,728539298,547,14456676636,2275010030⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch12_verified : batch12.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch16 : List Row := [
  ⟨240,81,1808,1865,157,766514558,604,14307980555,2256404112⟩,
  ⟨241,81,1865,1924,157,805189684,663,14165799555,2238820818⟩,
  ⟨242,82,1924,1985,168,779860123,724,14474144200,2212863197⟩,
  ⟨243,82,1985,2048,168,818618213,787,14332074885,2196473560⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch16_verified : batch16.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch20 : List Row := [
  ⟨244,82,2048,2113,168,858300615,852,14191900992,2180711188⟩,
  ⟨245,83,2113,2180,179,804317595,919,14470943860,2157583991⟩,
  ⟨246,83,2180,2250,179,843574965,989,14332214288,2143045844⟩,
  ⟨247,83,2250,2321,179,883439524,1060,14196098256,2128869466⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch20_verified : batch20.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch24 : List Row := [
  ⟨248,84,2321,2395,190,822768442,1134,14259444057,2111763503⟩,
  ⟨249,84,2395,2471,190,862069409,1210,14121842016,2098837753⟩,
  ⟨250,84,2471,2549,190,901884384,1288,13988464354,2086532732⟩,
  ⟨251,85,2549,2630,202,771254514,1369,14582519448,2052727403⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch24_verified : batch24.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch28 : List Row := [
  ⟨252,85,2630,2714,202,808954972,1453,14444632164,2036854385⟩,
  ⟨253,85,2714,2800,202,847312509,1539,14306507009,2021497758⟩,
  ⟨254,86,2800,2889,215,857899843,1628,14339468106,2004005264⟩,
  ⟨255,86,2889,2980,215,897240617,1719,14204645955,1983547738⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch28_verified : batch28.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch32 : List Row := [
  ⟨256,86,2980,3075,215,937194172,1814,14073487998,1966127394⟩,
  ⟨257,87,3075,3173,229,958773169,1912,14409184911,1941516242⟩,
  ⟨258,87,3173,3273,229,999743928,2012,14276706590,1925104111⟩,
  ⟨259,87,3273,3377,229,1041508433,2116,14148143422,1909510707⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch32_verified : batch32.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch36 : List Row := [
  ⟨260,88,3377,3485,244,905537145,2224,14455573354,1887386292⟩,
  ⟨261,88,3485,3595,244,945193849,2334,14321586114,1872658460⟩,
  ⟨262,88,3595,3709,244,985462289,2448,14193393055,1858713507⟩,
  ⟨263,89,3709,3827,260,951867259,2566,14336299470,1841112903⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch36_verified : batch36.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch40 : List Row := [
  ⟨264,89,3827,3949,260,991793812,2688,14209165024,1828073181⟩,
  ⟨265,89,3949,4074,260,1032488791,2813,14085709467,1815508021⟩,
  ⟨266,90,4074,4203,277,946509917,2942,14465994226,1796180607⟩,
  ⟨267,90,4203,4337,277,986013109,3076,14341487248,1778666213⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch40_verified : batch40.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch44 : List Row := [
  ⟨268,90,4337,4474,277,1026134506,3213,14218737231,1764569158⟩,
  ⟨269,91,4474,4616,295,967544590,3355,14448176521,1746161098⟩,
  ⟨270,91,4616,4763,295,1007149452,3502,14323574479,1733148268⟩,
  ⟨271,91,4763,4914,295,1047353728,3653,14201019938,1720575722⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch44_verified : batch44.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch48 : List Row := [
  ⟨272,92,4914,5070,314,1018064940,3809,14402448172,1703182908⟩,
  ⟨273,92,5070,5231,314,1058288915,3970,14279463399,1687206354⟩,
  ⟨274,92,5231,5397,314,1099113452,4136,14160228577,1672519458⟩,
  ⟨275,93,5397,5569,334,1059021243,4308,14245947673,1655735203⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch48_verified : batch48.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch52 : List Row := [
  ⟨276,93,5569,5745,334,1099454233,4484,14129982086,1639227962⟩,
  ⟨277,93,5745,5928,334,1140490359,4667,14017682773,1623886182⟩,
  ⟨278,94,5928,6116,356,1094747519,4855,14280616967,1604289178⟩,
  ⟨279,94,6116,6310,356,1135535956,5049,14165952474,1589944789⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch52_verified : batch52.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch56 : List Row := [
  ⟨280,94,6310,6511,356,1176799371,5250,14053654852,1576109428⟩,
  ⟨281,95,6511,6717,378,1104086655,5456,14205534936,1559543516⟩,
  ⟨282,95,6717,6930,378,1144685193,5669,14095508638,1543896765⟩,
  ⟨283,95,6930,7150,378,1185816906,5889,13986260956,1529570692⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch56_verified : batch56.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch60 : List Row := [
  ⟨284,96,7150,7377,403,1131140069,6116,14284078197,1510782177⟩,
  ⟨285,96,7377,7612,403,1171815008,6351,14172786888,1496633346⟩,
  ⟨286,96,7612,7853,403,1212977919,6592,14063722412,1482931673⟩,
  ⟨287,97,7853,8103,429,1159737162,6842,14183611736,1467307635⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch60_verified : batch60.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch64 : List Row := [
  ⟨288,97,8103,8360,429,1200417738,7099,14075323474,1454561738⟩,
  ⟨289,97,8360,8625,429,1241676409,7364,13969881540,1442323921⟩,
  ⟨290,98,8625,8899,457,1164113920,7638,14287406858,1423458533⟩,
  ⟨291,98,8899,9181,457,1204610182,7920,14181114368,1410500325⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch64_verified : batch64.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch68 : List Row := [
  ⟨292,98,9181,9473,457,1245572226,8212,14076477446,1398032731⟩,
  ⟨293,99,9473,9774,486,1167397267,8513,14234470823,1383257818⟩,
  ⟨294,99,9774,10084,486,1207593008,8823,14130646726,1371613448⟩,
  ⟨295,99,10084,10404,486,1248272971,9143,14029706259,1360407384⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch68_verified : batch68.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch72 : List Row := [
  ⟨296,100,10404,10734,518,1202656011,9473,14234792762,1346591339⟩,
  ⟨297,100,10734,11075,518,1243036701,9814,14133484084,1333967319⟩,
  ⟨298,100,11075,11427,518,1283860860,10166,14033388286,1322624218⟩,
  ⟨299,101,11427,11789,551,1268542284,10528,14161140149,1307680953⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch72_verified : batch72.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch76 : List Row := [
  ⟨300,101,11789,12164,551,1309519461,10903,14062650797,1295950864⟩,
  ⟨301,101,12164,12550,551,1350931141,11289,13965683059,1284577171⟩,
  ⟨302,102,12550,12948,586,1277090347,11687,14133424076,1271272655⟩,
  ⟨303,102,12948,13359,586,1317918962,12098,14037034800,1260709836⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch76_verified : batch76.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch80 : List Row := [
  ⟨304,102,13359,13783,586,1359170001,12522,13941814591,1250395657⟩,
  ⟨305,103,13783,14221,624,1309348299,12960,14238593501,1235242739⟩,
  ⟨306,103,14221,14672,624,1350215410,13411,14141953607,1224272670⟩,
  ⟨307,103,14672,15138,624,1391435550,13877,14047412899,1213707531⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch80_verified : batch80.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch84 : List Row := [
  ⟨308,104,15138,15619,665,1297722023,14358,14271890095,1200261642⟩,
  ⟨309,104,15619,16114,665,1338088943,14853,14176658429,1189453877⟩,
  ⟨310,104,16114,16626,665,1378901222,15365,14083956671,1178248032⟩,
  ⟨311,105,16626,17154,708,1344787456,15893,14204383110,1165620262⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch84_verified : batch84.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch88 : List Row := [
  ⟨312,105,17154,17698,708,1385465477,16437,14112853601,1155024742⟩,
  ⟨313,105,17698,18260,708,1426555835,16999,14023644193,1144457136⟩,
  ⟨314,106,18260,18840,753,1394267677,17579,14210659335,1132171605⟩,
  ⟨315,106,18840,19438,753,1435254795,18177,14121213014,1121681930⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch88_verified : batch88.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch92 : List Row := [
  ⟨316,106,19438,20055,753,1476619576,18794,14033349919,1111380330⟩,
  ⟨317,107,20055,20691,802,1427673459,19430,14166610720,1099833468⟩,
  ⟨318,107,20691,21348,802,1468756488,20087,14079004437,1089807186⟩,
  ⟨319,107,21348,22026,802,1510217762,20765,13992903223,1079779455⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch92_verified : batch92.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch96 : List Row := [
  ⟨320,108,22026,22725,854,1433842227,21464,14180524091,1067675967⟩,
  ⟨321,108,22725,23447,854,1474625669,22186,14094327049,1057804481⟩,
  ⟨322,108,23447,24191,854,1515819197,22930,14010036214,1048256657⟩,
  ⟨323,109,24191,24959,909,1451263078,23698,14181456212,1036677314⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch96_verified : batch96.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch100 : List Row := [
  ⟨324,109,24959,25751,909,1491970833,24490,14097544535,1027155911⟩,
  ⟨325,109,25751,26568,909,1533029120,25307,14015392055,1017961746⟩,
  ⟨326,110,26568,27412,967,1489299999,26151,14170447435,1007590236⟩,
  ⟨327,110,27412,28282,967,1530127157,27021,14088368566,998752714⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch100_verified : batch100.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch104 : List Row := [
  ⟨328,110,28282,29180,967,1571298058,27919,14008023777,989944039⟩,
  ⟨329,111,29180,30106,1030,1518795540,28845,14176547415,979674437⟩,
  ⟨330,111,30106,31062,1030,1559622583,29801,14096823172,971197300⟩,
  ⟨331,111,31062,32048,1030,1600805009,30787,14018376906,962544605⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch104_verified : batch104.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def batch108 : List Row := [
  ⟨332,112,32048,33065,1096,1534508403,31804,14222531847,951985347⟩,
  ⟨333,112,33065,34115,1096,1575228195,32854,14143609051,942997253⟩,
  ⟨334,112,34115,35198,1096,1616287833,33937,14066023854,934303683⟩,
  ⟨335,113,35198,36315,1167,1572678947,35054,14204286253,924176093⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem batch108_verified : batch108.all Row.valid = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def table := batch0 ++ batch4 ++ batch8 ++ batch12 ++ batch16 ++ batch20 ++ batch24 ++ batch28 ++ batch32 ++ batch36 ++ batch40 ++ batch44 ++ batch48 ++ batch52 ++ batch56 ++ batch60 ++ batch64 ++ batch68 ++ batch72 ++ batch76 ++ batch80 ++ batch84 ++ batch88 ++ batch92 ++ batch96 ++ batch100 ++ batch104 ++ batch108

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem checked : table.all Row.valid = true := by
  simp only [table,List.all_append,batch0_verified,batch4_verified,batch8_verified,batch12_verified,batch16_verified,batch20_verified,batch24_verified,batch28_verified,batch32_verified,batch36_verified,batch40_verified,batch44_verified,batch48_verified,batch52_verified,batch56_verified,batch60_verified,batch64_verified,batch68_verified,batch72_verified,batch76_verified,batch80_verified,batch84_verified,batch88_verified,batch92_verified,batch96_verified,batch100_verified,batch104_verified,batch108_verified,Bool.and_true]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem present : table.map Row.a = List.range' 224 112 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem verified {w : Row} (hw : w ∈ table) : Tested w :=
  tested (List.all_eq_true.mp checked w hw)

end SpectralChen.Resolvent.Finite.Early
end

/- SpectralChen.Reflection.GlobalOrderedEarlyJoin -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
def reflectedRow (w : Row) : SignedReflection.Reciprocal.Micro.Row :=
  ⟨25*w.a,25*w.b,38,w.iy,w.t⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem match_rows : table.map reflectedRow =
    (SignedReflection.Reciprocal.Micro.rows.drop 32).take 112 := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem in_table (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    ∃ w ∈ table, InRow N w := by
  let i := min 335 ⌊16*log N⌋₊
  have hx : 224 ≤ ⌊16*log N⌋₊ := Nat.le_floor (by push_cast; linarith only [hl])
  have hi : i ∈ table.map Row.a := by
    rw [present,List.mem_range'_1]
    unfold i
    omega
  obtain ⟨w,hw,ha⟩ := List.mem_map.mp hi
  refine ⟨w,hw,verified hw,he,?_,?_⟩
  · rw [ha]
    have hh : (i:ℝ) ≤ 16*log N := (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by linarith only [hl]))
    linarith only [hh]
  rw [Row.b,ha,Nat.cast_add,Nat.cast_one]
  unfold i
  rcases min_choice 335 ⌊16*log N⌋₊ with hx|hx
  · rw [hx]; push_cast; linarith only [hu]
  rw [hx]
  linarith only [Nat.lt_floor_add_one (16*log N)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem weight (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    B .first N Z * 0.004 ≤ representationWeight .first N Z := by
  obtain ⟨w,hw,h⟩ := in_table he hl hu
  have hm := List.mem_map_of_mem (f:=reflectedRow) hw
  rw [match_rows] at hm
  have hr := List.mem_of_mem_drop (List.mem_of_mem_take hm)
  apply h.success G
  have hl' : ((reflectedRow w).lo:ℝ)/400 ≤ log N := by
    dsimp only [reflectedRow]; push_cast; linarith only [h.low]
  have hu' : log N ≤ ((reflectedRow w).hi:ℝ)/400 := by
    dsimp only [reflectedRow]; push_cast; linarith only [h.top]
  simpa only [reflectedRow,Z,scale,U,Nat.cast_ofNat] using
    SignedReflection.Reciprocal.Micro.reflected G hr N h.premise.pos hl' hu'

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem positive (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    ∃ t ∈ rows .first N Z, good (N-t) := by
  have h := weight G he hl hu
  obtain ⟨w,_,hh⟩ := in_table he hl hu
  exact exists_good ((mul_pos (B_pos hh.premise.hn .first Z) (by norm_num)).trans_le h)

open SignedReflection.Packets.Quantitative (Rstar numerical weight_card)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem quantitative (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have h₁ := (weight G he hl hu).trans (weight_card N Z)
  obtain ⟨w,_,h⟩ := in_table he hl hu
  have hs := B_pos h.premise.hn .first Z
  apply numerical (density:=V N Z)
    (Nat.cast_pos.mpr h.premise.pos) (by linarith only [hl])
  · linarith only [mul_le_mul (density N) hl (by norm_num) (V_pos N Z).le]
  change 0.000970388 * B .first N Z ≤ _
  linarith only [h₁,hs]

end SpectralChen.Resolvent.Finite.Early

end
end

/- Chen.Intervals.S02.S02 -/
section
namespace SignedReflection
open Targets Packets.Quantitative Real

theorem below21 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hu : log N < 21) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 14 with h|h
  · exact FiniteBits.finite_count hn he h
  exact SpectralChen.Resolvent.Finite.Early.quantitative G he h hu.le

theorem s02 : RangeBound 14 21 := fun G N hn he _ hi => below21 G N hn he hi

end SignedReflection
end

/- Chen.Intervals.S678.S678 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open Real
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos representationWeight comparison correction
  cutoffs_of_log V debit tripleWeight)
open SpectralChen.Lanes (val)
open SignedReflection.Packets.Quantitative
open SignedReflection.Targets (GRH RangeBound)
open S09 (Row)
variable {N : ℕ} {r : Row} {t : Quote} {z : OpeningGroup} {h : Bool}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem cell_budget (p : Notes h r z t) :
    val (negative z r (root h z r)) + cost h r z t + charge3 r t z h ≤ 0.999 := by
  have hl := ticket_budget p.pos p.money
  unfold cost charge3
  linarith only [hl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem retained (G : GRH) (p : Notes h r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : if h then r ∈ S08.rows else r ∈ S67.rows) :
    0.0009 * B .first N (exp (r.iz/128)) ≤ representationWeight .first N (exp (r.iz/128)) := by
  have b := B_pos hn .first (exp (r.iz/128))
  have hg := p.toPlace.shape_of G hn ha hb
  have hx := p.minimum G hn he ha hb
  have hcut : 1 ≤ exp (r.iz/128) ∧ exp (r.iz/128) ≤ exp (r.iy/128) ∧
      (N:ℝ) ≤ exp (r.iz/128)*exp (r.iy/128)^3 := by
    apply cutoffs_of_log hn (by positivity)
    · linarith only [hg.zmax,hg.low,hg.ymin]
    · have ht : (r.hi:ℝ) ≤ r.iz+3*r.iy := by exact_mod_cast p.cover
      linarith only [ht,hb]
  have hu := comparison (w:=.first) hcut
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu
  have hp := mul_le_mul_of_nonneg_right (cell_budget p) b.le
  cases h
  · have hD := early_ordinary G hr p hn he ha hb
    have hT := early_reflect G hr p hn ha hb
    rw [div_le_iff₀ b] at hT
    linarith only [hu,hx,hD,hT,hp,b]
  · have hD := mid_ordinary G p hn he ha hb
    have hT := mid_reflect G hr p hn ha hb
    rw [div_le_iff₀ b] at hT
    linarith only [hu,hx,hD,hT,hp,b]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem count (G : GRH) (p : Notes h r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : if h then r ∈ S08.rows else r ∈ S67.rows) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hg := p.toPlace.shape_of G hn ha hb
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log N := by linarith only [hg.low]
  have hw := (retained G p hn he ha hb hr).trans (weight_card N _)
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 1000*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hg.unit hn'.le,mul_le_mul_of_nonneg_right hw hL.le,hn']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem middle (G : GRH) (hr : r ∈ S08.rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hv : S08.rows.all high = true := by decide +kernel
  have hh := List.all_eq_true.mp hv r hr
  apply count G (notes (r:=r) (List.mem_append_right _ hr)) hn he ha hb
  rwa [hh,ite_eq_left rfl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem earlier (G : GRH) (hr : r ∈ S67.rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hv : S67.rows.all (fun t => !(high t)) = true := by decide +kernel
  have hh := List.all_eq_true.mp hv r hr
  have h' : high r = false := by simpa using hh
  apply count G (notes (r:=r) (List.mem_append_left _ hr)) hn he ha hb
  rwa [h',ite_eq_right (by decide : false ≠ true)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem s06 : RangeBound 56 62 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S06.cover ha hb.le
  exact earlier G (r:=r) (List.mem_append_left _ hr) hn he h₁ h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem s07 : RangeBound 62 67 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S07.cover ha hb.le
  exact earlier G (r:=r) (List.mem_append_right _ hr) hn he h₁ h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem s08 : RangeBound 67 106 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S08.cover ha hb.le
  exact middle G hr hn he h₁ h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem above56 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hL : 56 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 62 with h|h
  · exact s06 G N hn he hL h
  rcases lt_or_ge (log N) 67 with h'|h'
  · exact s07 G N hn he h h'
  rcases lt_or_ge (log N) 106 with h|h
  · exact s08 G N hn he h' h
  exact S09.above106 G N hn he h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem chen_above_56 (G : GRH) (N : ℕ) (he : Even N) (hL : 56 ≤ log N) :
    SignedReflection.solution N := by
  have hn : 4 ≤ N := by
    by_contra! h
    have hu : log N ≤ N := by linarith only [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N)]
    have h' : (N:ℝ) < 4 := by exact_mod_cast h
    linarith
  exact solution_of_count (by positivity) (above56 G N hn he hL)

end SignedReflection.Reciprocal.Lower
end
end

/- Chen.Intervals.S45.S45 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SignedReflection.Reciprocal.Lower (norm Quote)
open Real
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos representationWeight comparison correction
  cutoffs_of_log V debit tripleWeight)
open SpectralChen.Lanes (val)
open SignedReflection.Packets.Quantitative
open SignedReflection.Targets (GRH RangeBound)
open S09 (Row)
variable {N : ℕ} {r : Row} {t : Quote} {z : OpeningGroup} {a : ℕ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem retained (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : r ∈ S45.rows) :
    0.0009 * B .first N (exp (r.iz/128)) ≤ representationWeight .first N (exp (r.iz/128)) := by
  have b := B_pos hn .first (exp (r.iz/128))
  have hg := p.toPlace.shape_of G hn ha hb
  have hx := p.minimum G hn he ha hb
  have hcut : 1 ≤ exp (r.iz/128) ∧ exp (r.iz/128) ≤ exp (r.iy/128) ∧
      (N:ℝ) ≤ exp (r.iz/128)*exp (r.iy/128)^3 := by
    apply cutoffs_of_log hn (by positivity)
    · linarith only [hg.zmax,hg.low,hg.ymin]
    · have ht : (r.hi:ℝ) ≤ r.iz+3*r.iy := by exact_mod_cast p.cover
      linarith only [ht,hb]
  have hu := comparison (w:=.first) hcut
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu

  have hp := mul_le_mul_of_nonneg_right (ticket_budget p.pos p.money) b.le
  have hD := charge G p hn he ha hb
  have hT := reflect G hr p hn ha hb
  rw [div_le_iff₀ b] at hT
  unfold cost at hD
  linarith only [hu,hx,hD,hT,hp,b]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem lower_card (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : r ∈ S45.rows) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hg := p.toPlace.shape_of G hn ha hb
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log N := by linarith only [hg.low]
  have hw := (retained G p hn he ha hb hr).trans (weight_card N _)
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 1000*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hg.unit hn'.le,mul_le_mul_of_nonneg_right hw hL.le,hn']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem s04 : RangeBound 42.28 50 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S04.cover ha hb.le
  have hh : r ∈ S45.rows := List.mem_append_left _ hr
  exact lower_card G (notes hh) hn he h₁ h₂ hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem s05 : RangeBound 50 56 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S05.cover ha hb.le
  have hh : r ∈ S45.rows := List.mem_append_right _ hr
  exact lower_card G (notes hh) hn he h₁ h₂ hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem above42_28 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hL : 42.28 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 50 with h|h
  · exact s04 G N hn he hL h
  rcases lt_or_ge (log N) 56 with h'|h'
  · exact s05 G N hn he h h'
  exact SignedReflection.Reciprocal.Lower.above56 G N hn he h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem chen_above_42_28 (G : GRH) (N : ℕ) (he : Even N) (hL : 42.28 ≤ log N) :
    SignedReflection.solution N := by
  have hn : 4 ≤ N := by
    by_contra! h
    have hu : log N ≤ N := by linarith only [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N)]
    have h' : (N:ℝ) < 4 := by exact_mod_cast h
    linarith
  exact solution_of_count (by positivity) (above42_28 G N hn he hL)

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Estimates.Early.ReciprocalHighFact -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real SpectralChen.Intervals.Rows SignedReflection.Targets
open Ordered (Cell)

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows0 := (Ordered.Micro.current.drop 0).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK0 : hrows0.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows1 := (Ordered.Micro.current.drop 2).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK1 : hrows1.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows2 := (Ordered.Micro.current.drop 4).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK2 : hrows2.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows3 := (Ordered.Micro.current.drop 6).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK3 : hrows3.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows4 := (Ordered.Micro.current.drop 8).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK4 : hrows4.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows5 := (Ordered.Micro.current.drop 10).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK5 : hrows5.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows6 := (Ordered.Micro.current.drop 12).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK6 : hrows6.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows7 := (Ordered.Micro.current.drop 14).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK7 : hrows7.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows8 := (Ordered.Micro.current.drop 16).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK8 : hrows8.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows9 := (Ordered.Micro.current.drop 18).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK9 : hrows9.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows10 := (Ordered.Micro.current.drop 20).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK10 : hrows10.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows11 := (Ordered.Micro.current.drop 22).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK11 : hrows11.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows12 := (Ordered.Micro.current.drop 24).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK12 : hrows12.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows13 := (Ordered.Micro.current.drop 26).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK13 : hrows13.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows14 := (Ordered.Micro.current.drop 28).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK14 : hrows14.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows15 := (Ordered.Micro.current.drop 30).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK15 : hrows15.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows16 := (Ordered.Micro.current.drop 32).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK16 : hrows16.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows17 := (Ordered.Micro.current.drop 34).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK17 : hrows17.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows18 := (Ordered.Micro.current.drop 36).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK18 : hrows18.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows19 := (Ordered.Micro.current.drop 38).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK19 : hrows19.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows20 := (Ordered.Micro.current.drop 40).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK20 : hrows20.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows21 := (Ordered.Micro.current.drop 42).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK21 : hrows21.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows22 := (Ordered.Micro.current.drop 44).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK22 : hrows22.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows23 := (Ordered.Micro.current.drop 46).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK23 : hrows23.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows24 := (Ordered.Micro.current.drop 48).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK24 : hrows24.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows25 := (Ordered.Micro.current.drop 50).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK25 : hrows25.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows26 := (Ordered.Micro.current.drop 52).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK26 : hrows26.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows27 := (Ordered.Micro.current.drop 54).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK27 : hrows27.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows28 := (Ordered.Micro.current.drop 56).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK28 : hrows28.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows29 := (Ordered.Micro.current.drop 58).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK29 : hrows29.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows30 := (Ordered.Micro.current.drop 60).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK30 : hrows30.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows31 := (Ordered.Micro.current.drop 62).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK31 : hrows31.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows32 := (Ordered.Micro.current.drop 64).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK32 : hrows32.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows33 := (Ordered.Micro.current.drop 66).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK33 : hrows33.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows34 := (Ordered.Micro.current.drop 68).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK34 : hrows34.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows35 := (Ordered.Micro.current.drop 70).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK35 : hrows35.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows36 := (Ordered.Micro.current.drop 72).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK36 : hrows36.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows37 := (Ordered.Micro.current.drop 74).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK37 : hrows37.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows38 := (Ordered.Micro.current.drop 76).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK38 : hrows38.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows39 := (Ordered.Micro.current.drop 78).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK39 : hrows39.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows40 := (Ordered.Micro.current.drop 80).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK40 : hrows40.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows41 := (Ordered.Micro.current.drop 82).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK41 : hrows41.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows42 := (Ordered.Micro.current.drop 84).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK42 : hrows42.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows43 := (Ordered.Micro.current.drop 86).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK43 : hrows43.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows44 := (Ordered.Micro.current.drop 88).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK44 : hrows44.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows45 := (Ordered.Micro.current.drop 90).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK45 : hrows45.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows46 := (Ordered.Micro.current.drop 92).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK46 : hrows46.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows47 := (Ordered.Micro.current.drop 94).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK47 : hrows47.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows48 := (Ordered.Micro.current.drop 96).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK48 : hrows48.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows49 := (Ordered.Micro.current.drop 98).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK49 : hrows49.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows50 := (Ordered.Micro.current.drop 100).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK50 : hrows50.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows51 := (Ordered.Micro.current.drop 102).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK51 : hrows51.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private def hrows52 := (Ordered.Micro.current.drop 104).take 2
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK52 : hrows52.all highOK = true := by decide +kernel

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
theorem high_all : Ordered.Micro.current.all highOK = true := by
  have hu : Ordered.Micro.current = hrows0 ++
      hrows1 ++
      hrows2 ++
      hrows3 ++
      hrows4 ++
      hrows5 ++
      hrows6 ++
      hrows7 ++
      hrows8 ++
      hrows9 ++
      hrows10 ++
      hrows11 ++
      hrows12 ++
      hrows13 ++
      hrows14 ++
      hrows15 ++
      hrows16 ++
      hrows17 ++
      hrows18 ++
      hrows19 ++
      hrows20 ++
      hrows21 ++
      hrows22 ++
      hrows23 ++
      hrows24 ++
      hrows25 ++
      hrows26 ++
      hrows27 ++
      hrows28 ++
      hrows29 ++
      hrows30 ++
      hrows31 ++
      hrows32 ++
      hrows33 ++
      hrows34 ++
      hrows35 ++
      hrows36 ++
      hrows37 ++
      hrows38 ++
      hrows39 ++
      hrows40 ++
      hrows41 ++
      hrows42 ++
      hrows43 ++
      hrows44 ++
      hrows45 ++
      hrows46 ++
      hrows47 ++
      hrows48 ++
      hrows49 ++
      hrows50 ++
      hrows51 ++
      hrows52 := by rfl
  rw [hu]
  simp only [List.all_append,Bool.true_and,rowsOK0,rowsOK1,rowsOK2,rowsOK3,rowsOK4,rowsOK5,rowsOK6,rowsOK7,rowsOK8,rowsOK9,rowsOK10,rowsOK11,rowsOK12,rowsOK13,rowsOK14,rowsOK15,rowsOK16,rowsOK17,rowsOK18,rowsOK19,rowsOK20,rowsOK21,rowsOK22,rowsOK23,rowsOK24,rowsOK25,rowsOK26,rowsOK27,rowsOK28,rowsOK29,rowsOK30,rowsOK31,rowsOK32,rowsOK33,rowsOK34,rowsOK35,rowsOK36,rowsOK37,rowsOK38,rowsOK39,rowsOK40,rowsOK41,rowsOK42,rowsOK43,rowsOK44,rowsOK45,rowsOK46,rowsOK47,rowsOK48,rowsOK49,rowsOK50,rowsOK51,rowsOK52]

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 32768 in
theorem high_cost (G : GRH) {p : Ordered.Lower.Row} {c : Ordered.Cell}
    (hp : p ∈ Ordered.Micro.current) (hm : Ordered.Micro.Matches c p)
    (N : ℕ) (hn : 0 < N) (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400) :
    c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((highM p:ℝ)/2^52) := by
  exact high_row G (List.all_eq_true.mp high_all p hp) hm N hn ha hb

end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Intervals.S03.S03 -/
section
namespace SignedReflection.Reciprocal.Micro
open SignedReflection.Targets Real
open SpectralChen.Intervals.Rows (B tripleWeight)

set_option maxHeartbeats 1100000 in
theorem reflected_cost {r : Row} {N : ℕ} (G : GRH) (hr : r ∈ testRows)
    (h : r.Scene N) :
    tripleWeight .first N (exp r.Z) (exp r.Y) ≤ B .first N (exp r.Z)*r.refund := by
  have hN : 0 < N := by have := h.hn; omega
  rcases lookup hr with hlow|⟨p,hp,hacc⟩
  · exact reflected G hlow N hN h.ha h.hb
  apply upper_price G h hp hacc
  intro c hc
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hlo,hhi⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hacc
  have hu := high_cost G hp hc N hN (by rw [←hlo]; exact h.ha) (by rw [←hhi]; exact h.hb)
  simpa only [SpectralChen.Lanes.S,Nat.cast_pow,Nat.cast_ofNat] using hu

set_option maxHeartbeats 1100000 in
theorem s03 : RangeBound 21 42.28 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h1,h2⟩ := span ha hb
  have h : r.Scene N := ⟨Row.decode (List.all_eq_true.mp testRows_paid r hr),hn,he,h1,h2⟩
  exact h.result G (reflected_cost G hr h)

end SignedReflection.Reciprocal.Micro
end
