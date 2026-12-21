import Conjectures.Goldbach.ZwsAll.Batch41
import Conjectures.Goldbach.ZwsAll.ReciprocalMicroData1

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Early.ReciprocalMicroPackets -/
section
namespace SignedReflection.Reciprocal.Micro
open SpectralChen.Resolvent.Finite (prec lower)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
structure Packet where
  r : Row
  y : ℕ
  d : ℕ
  c : ℕ
  n : ℕ
  H : ℕ
  minN : ℕ
  verified : Curve y (if c = 24 then w24 else w30) n H

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def Packet.z (p : Packet) := 4*p.r.iz
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def Packet.step (p : Packet) := if p.c = 24 then 2 else 4
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def Packet.pay (p : Packet) (D : ℕ) := mainPay p.z p.y p.d p.n p.H D
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def Packet.enough (p : Packet) (D : ℕ) := decide
  (6*p.r.hi*(28*E^3+p.pay D*p.minN) ≤ 1600*p.minN*E*vbase p.r.iz*p.r.m)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def verified (p : Packet) : Bool :=
  let r := p.r
  decide ((r.iz = 38 ∨ r.iz = 40 ∨ r.iz = 45 ∨ r.iz = 47 ∨ r.iz = 50) ∧
    152 ≤ p.z ∧ r.iz ≤ r.iy ∧ 1000 ≤ r.hi ∧ p.y+1 = 4*r.iy ∧
    p.d*400 = 64*r.hi ∧ p.d*400 ≤ 64*r.lo + 800*p.step ∧
    p.d ≤ 2*p.y + 2 + 834 ∧ p.d ≤ p.z + 1668 ∧ p.step ≤ p.d ∧
    (p.c=24 ∨ p.c=30) ∧ r.hi ≤ p.c*400 ∧
    p.d-p.z-2*p.y < p.n ∧ p.d-p.z-2*p.y < 512 ∧
    0 < p.minN ∧ p.minN*prec ≤ lower r.lo 400 ∧
    vec 1 (mainQ p.z) (p.d-2*p.y-2-p.z) * vec 1 (mainR p.y) (p.d-p.z-2*p.y)
      * vec 1 (atN R p.H) p.n < radix) &&
  p.enough p.d && p.enough (p.d-p.step)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch0 : List Packet := [
  ⟨⟨4800,4825,38,65,483207488⟩,259,772,24,107,h259_24,162754,cv259_24⟩,
  ⟨⟨4825,4850,38,65,511595572⟩,259,776,24,107,h259_24,173251,cv259_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid0 : batch0.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch1 : List Packet := [
  ⟨⟨4850,4875,38,66,488921069⟩,263,780,24,111,h263_24,184425,cv263_24⟩,
  ⟨⟨4875,4900,38,66,518047249⟩,263,784,24,111,h263_24,196319,cv263_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid1 : batch1.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch2 : List Packet := [
  ⟨⟨4900,4925,38,66,548399823⟩,263,788,24,111,h263_24,208981,cv263_24⟩,
  ⟨⟨4925,4950,38,67,496076602⟩,267,792,24,115,h267_24,222459,cv267_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid2 : batch2.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch3 : List Packet := [
  ⟨⟨4950,4975,38,67,526357832⟩,267,796,24,115,h267_24,236806,cv267_24⟩,
  ⟨⟨4975,5000,38,67,557257914⟩,267,800,24,115,h267_24,252079,cv267_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid3 : batch3.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch4 : List Packet := [
  ⟨⟨5000,5025,38,68,463252417⟩,271,804,24,119,h271_24,268337,cv271_24⟩,
  ⟨⟨5025,5050,38,68,492232300⟩,271,808,24,119,h271_24,285643,cv271_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid4 : batch4.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch5 : List Packet := [
  ⟨⟨5050,5075,38,68,522536514⟩,271,812,24,119,h271_24,304065,cv271_24⟩,
  ⟨⟨5075,5100,38,69,403812770⟩,275,816,24,123,h275_24,323676,cv275_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid5 : batch5.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch6 : List Packet := [
  ⟨⟨5100,5125,38,69,431379238⟩,275,820,24,123,h275_24,344551,cv275_24⟩,
  ⟨⟨5125,5150,38,69,459723454⟩,275,824,24,123,h275_24,366773,cv275_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid6 : batch6.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch7 : List Packet := [
  ⟨⟨5150,5175,38,70,489268372⟩,279,828,24,127,h279_24,390428,cv279_24⟩,
  ⟨⟨5175,5200,38,70,520526046⟩,279,832,24,127,h279_24,415608,cv279_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid7 : batch7.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch8 : List Packet := [
  ⟨⟨5200,5225,38,70,552853948⟩,279,836,24,127,h279_24,442413,cv279_24⟩,
  ⟨⟨5225,5250,38,71,443119256⟩,283,840,24,131,h283_24,470946,cv283_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid8 : batch8.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch9 : List Packet := [
  ⟨⟨5250,5275,38,71,472796234⟩,283,844,24,131,h283_24,501320,cv283_24⟩,
  ⟨⟨5275,5300,38,71,503607149⟩,283,848,24,131,h283_24,533652,cv283_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid9 : batch9.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch10 : List Packet := [
  ⟨⟨5300,5325,38,72,535991027⟩,287,852,24,135,h287_24,568070,cv287_24⟩,
  ⟨⟨5325,5350,38,72,568947179⟩,287,856,24,135,h287_24,604707,cv287_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid10 : batch10.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch11 : List Packet := [
  ⟨⟨5350,5375,38,72,603521850⟩,287,860,24,135,h287_24,643707,cv287_24⟩,
  ⟨⟨5375,5400,38,73,564525854⟩,291,864,24,139,h291_24,685223,cv291_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid11 : batch11.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch12 : List Packet := [
  ⟨⟨5400,5425,38,73,598538810⟩,291,868,24,139,h291_24,729416,cv291_24⟩,
  ⟨⟨5425,5450,38,73,634301738⟩,291,872,24,139,h291_24,776459,cv291_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid12 : batch12.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch13 : List Packet := [
  ⟨⟨5450,5475,38,74,611509883⟩,295,876,24,143,h295_24,826537,cv295_24⟩,
  ⟨⟨5475,5500,38,74,647769563⟩,295,880,24,143,h295_24,879844,cv295_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid13 : batch13.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch14 : List Packet := [
  ⟨⟨5500,5525,38,74,684765481⟩,295,884,24,143,h295_24,936589,cv295_24⟩,
  ⟨⟨5525,5550,38,75,596439424⟩,299,888,24,151,h299_24,996993,cv299_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid14 : batch14.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch15 : List Packet := [
  ⟨⟨5550,5575,38,75,631504104⟩,299,892,24,151,h299_24,1061294,cv299_24⟩,
  ⟨⟨5575,5600,38,75,667904790⟩,299,896,24,151,h299_24,1129742,cv299_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid15 : batch15.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch16 : List Packet := [
  ⟨⟨5600,5625,38,75,705401858⟩,299,900,24,151,h299_24,1202604,cv299_24⟩,
  ⟨⟨5625,5650,38,76,524473779⟩,303,904,24,151,h303_24,1280165,cv303_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid16 : batch16.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch17 : List Packet := [
  ⟨⟨5650,5675,38,76,557376158⟩,303,908,24,151,h303_24,1362729,cv303_24⟩,
  ⟨⟨5675,5700,38,77,591335751⟩,307,912,24,155,h307_24,1450617,cv307_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid17 : batch17.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch18 : List Packet := [
  ⟨⟨5700,5725,38,77,626157281⟩,307,916,24,155,h307_24,1544174,cv307_24⟩,
  ⟨⟨5725,5750,38,77,662153152⟩,307,920,24,155,h307_24,1643765,cv307_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid18 : batch18.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch19 : List Packet := [
  ⟨⟨5750,5775,38,78,667136116⟩,311,924,24,159,h311_24,1749778,cv311_24⟩,
  ⟨⟨5775,5800,38,78,704253230⟩,311,928,24,159,h311_24,1862629,cv311_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid19 : batch19.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch20 : List Packet := [
  ⟨⟨5800,5825,38,78,742200810⟩,311,932,24,159,h311_24,1982759,cv311_24⟩,
  ⟨⟨5825,5850,38,79,677135652⟩,315,936,24,163,h315_24,2110636,cv315_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid20 : batch20.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch21 : List Packet := [
  ⟨⟨5850,5875,38,79,714003574⟩,315,940,24,163,h315_24,2246760,cv315_24⟩,
  ⟨⟨5875,5900,38,79,751810995⟩,315,944,24,163,h315_24,2391664,cv315_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid21 : batch21.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch22 : List Packet := [
  ⟨⟨5900,5925,38,80,724453547⟩,319,948,24,167,h319_24,2545913,cv319_24⟩,
  ⟨⟨5925,5950,38,80,762367386⟩,319,952,24,167,h319_24,2710110,cv319_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid22 : batch22.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch23 : List Packet := [
  ⟨⟨5950,5975,38,80,801360165⟩,319,956,24,167,h319_24,2884897,cv319_24⟩,
  ⟨⟨5975,6000,38,81,728539298⟩,323,960,24,171,h323_24,3070957,cv323_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid23 : batch23.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch24 : List Packet := [
  ⟨⟨6000,6025,38,81,766514558⟩,323,964,24,171,h323_24,3269017,cv323_24⟩,
  ⟨⟨6025,6050,38,81,805189684⟩,323,968,24,171,h323_24,3479850,cv323_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid24 : batch24.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch25 : List Packet := [
  ⟨⟨6050,6075,38,82,779860123⟩,327,972,24,175,h327_24,3704281,cv327_24⟩,
  ⟨⟨6075,6100,38,82,818618213⟩,327,976,24,175,h327_24,3943187,cv327_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid25 : batch25.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch26 : List Packet := [
  ⟨⟨6100,6125,38,82,858300615⟩,327,980,24,175,h327_24,4197501,cv327_24⟩,
  ⟨⟨6125,6150,38,83,804317595⟩,331,984,24,179,h331_24,4468216,cv331_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid26 : batch26.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch27 : List Packet := [
  ⟨⟨6150,6175,38,83,843574965⟩,331,988,24,179,h331_24,4756392,cv331_24⟩,
  ⟨⟨6175,6200,38,83,883439524⟩,331,992,24,179,h331_24,5063153,cv331_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid27 : batch27.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch28 : List Packet := [
  ⟨⟨6200,6225,38,84,822768442⟩,335,996,24,183,h335_24,5389698,cv335_24⟩,
  ⟨⟨6225,6250,38,84,862069409⟩,335,1000,24,183,h335_24,5737304,cv335_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid28 : batch28.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch29 : List Packet := [
  ⟨⟨6250,6275,38,84,901884384⟩,335,1004,24,183,h335_24,6107328,cv335_24⟩,
  ⟨⟨6275,6300,38,85,771254514⟩,339,1008,24,187,h339_24,6501217,cv339_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid29 : batch29.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch30 : List Packet := [
  ⟨⟨6300,6325,38,85,808954972⟩,339,1012,24,187,h339_24,6920509,cv339_24⟩,
  ⟨⟨6325,6350,38,85,847312509⟩,339,1016,24,187,h339_24,7366844,cv339_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid30 : batch30.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch31 : List Packet := [
  ⟨⟨6350,6375,38,86,857899843⟩,343,1020,24,191,h343_24,7841965,cv343_24⟩,
  ⟨⟨6375,6400,38,86,897240617⟩,343,1024,24,191,h343_24,8347728,cv343_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid31 : batch31.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch32 : List Packet := [
  ⟨⟨6400,6425,38,86,937194172⟩,343,1028,24,191,h343_24,8886110,cv343_24⟩,
  ⟨⟨6425,6450,38,87,958773169⟩,347,1032,24,195,h347_24,9459215,cv347_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid32 : batch32.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch33 : List Packet := [
  ⟨⟨6450,6475,38,87,999743928⟩,347,1036,24,195,h347_24,10069282,cv347_24⟩,
  ⟨⟨6475,6500,38,87,1041508433⟩,347,1040,24,195,h347_24,10718695,cv347_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid33 : batch33.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch34 : List Packet := [
  ⟨⟨6500,6525,38,88,905537145⟩,351,1044,24,199,h351_24,11409991,cv351_24⟩,
  ⟨⟨6525,6550,38,88,945193849⟩,351,1048,24,199,h351_24,12145873,cv351_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid34 : batch34.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch35 : List Packet := [
  ⟨⟨6550,6575,38,88,985462289⟩,351,1052,24,199,h351_24,12929214,cv351_24⟩,
  ⟨⟨6575,6600,38,89,951867259⟩,355,1056,24,203,h355_24,13763077,cv355_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid35 : batch35.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch36 : List Packet := [
  ⟨⟨6600,6625,38,89,991793812⟩,355,1060,24,203,h355_24,14650719,cv355_24⟩,
  ⟨⟨6625,6650,38,89,1032488791⟩,355,1064,24,203,h355_24,15595609,cv355_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid36 : batch36.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch37 : List Packet := [
  ⟨⟨6650,6675,38,90,946509917⟩,359,1068,24,207,h359_24,16601440,cv359_24⟩,
  ⟨⟨6675,6700,38,90,986013109⟩,359,1072,24,207,h359_24,17672140,cv359_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid37 : batch37.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch38 : List Packet := [
  ⟨⟨6700,6725,38,90,1026134506⟩,359,1076,24,207,h359_24,18811896,cv359_24⟩,
  ⟨⟨6725,6750,38,91,967544590⟩,363,1080,24,211,h363_24,20025159,cv363_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid38 : batch38.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch39 : List Packet := [
  ⟨⟨6750,6775,38,91,1007149452⟩,363,1084,24,211,h363_24,21316670,cv363_24⟩,
  ⟨⟨6775,6800,38,91,1047353728⟩,363,1088,24,211,h363_24,22691478,cv363_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid39 : batch39.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch40 : List Packet := [
  ⟨⟨6800,6825,38,92,1018064940⟩,367,1092,24,215,h367_24,24154952,cv367_24⟩,
  ⟨⟨6825,6850,38,92,1058288915⟩,367,1096,24,215,h367_24,25712813,cv367_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid40 : batch40.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch41 : List Packet := [
  ⟨⟨6850,6875,38,92,1099113452⟩,367,1100,24,215,h367_24,27371147,cv367_24⟩,
  ⟨⟨6875,6900,38,93,1059021243⟩,371,1104,24,219,h371_24,29136434,cv371_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid41 : batch41.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch42 : List Packet := [
  ⟨⟨6900,6925,38,93,1099454233⟩,371,1108,24,219,h371_24,31015573,cv371_24⟩,
  ⟨⟨6925,6950,38,93,1140490359⟩,371,1112,24,219,h371_24,33015905,cv371_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid42 : batch42.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch43 : List Packet := [
  ⟨⟨6950,6975,38,94,1094747519⟩,375,1116,24,223,h375_24,35145248,cv375_24⟩,
  ⟨⟨6975,7000,38,94,1135535956⟩,375,1120,24,223,h375_24,37411922,cv375_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid43 : batch43.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch44 : List Packet := [
  ⟨⟨7000,7025,38,94,1176799371⟩,375,1124,24,223,h375_24,39824784,cv375_24⟩,
  ⟨⟨7025,7050,38,95,1104086655⟩,379,1128,24,227,h379_24,42393262,cv379_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid44 : batch44.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch45 : List Packet := [
  ⟨⟨7050,7075,38,95,1144685193⟩,379,1132,24,227,h379_24,45127392,cv379_24⟩,
  ⟨⟨7075,7100,38,95,1185816906⟩,379,1136,24,227,h379_24,48037859,cv379_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid45 : batch45.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch46 : List Packet := [
  ⟨⟨7100,7125,38,96,1131140069⟩,383,1140,24,231,h383_24,51136035,cv383_24⟩,
  ⟨⟨7125,7150,38,96,1171815008⟩,383,1144,24,231,h383_24,54434026,cv383_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid46 : batch46.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch47 : List Packet := [
  ⟨⟨7150,7175,38,96,1212977919⟩,383,1148,24,231,h383_24,57944719,cv383_24⟩,
  ⟨⟨7175,7200,38,97,1159737162⟩,387,1152,24,235,h387_24,61681832,cv387_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid47 : batch47.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch48 : List Packet := [
  ⟨⟨7200,7225,38,97,1200417738⟩,387,1156,24,235,h387_24,65659969,cv387_24⟩,
  ⟨⟨7225,7250,38,97,1241676409⟩,387,1160,24,235,h387_24,69894673,cv387_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid48 : batch48.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch49 : List Packet := [
  ⟨⟨7250,7275,38,98,1164113920⟩,391,1164,24,239,h391_24,74402492,cv391_24⟩,
  ⟨⟨7275,7300,38,98,1204610182⟩,391,1168,24,239,h391_24,79201040,cv391_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid49 : batch49.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch50 : List Packet := [
  ⟨⟨7300,7325,38,98,1245572226⟩,391,1172,24,239,h391_24,84309069,cv391_24⟩,
  ⟨⟨7325,7350,38,99,1167397267⟩,395,1176,24,243,h395_24,89746537,cv395_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid50 : batch50.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch51 : List Packet := [
  ⟨⟨7350,7375,38,99,1207593008⟩,395,1180,24,243,h395_24,95534691,cv395_24⟩,
  ⟨⟨7375,7400,38,99,1248272971⟩,395,1184,24,243,h395_24,101696149,cv395_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid51 : batch51.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch52 : List Packet := [
  ⟨⟨7400,7425,38,100,1202656011⟩,399,1188,24,247,h399_24,108254987,cv399_24⟩,
  ⟨⟨7425,7450,38,100,1243036701⟩,399,1192,24,247,h399_24,115236834,cv399_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid52 : batch52.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch53 : List Packet := [
  ⟨⟨7450,7475,38,100,1283860860⟩,399,1196,24,247,h399_24,122668971,cv399_24⟩,
  ⟨⟨7475,7500,38,101,1268542284⟩,403,1200,24,251,h403_24,130580440,cv403_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid53 : batch53.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch54 : List Packet := [
  ⟨⟨7500,7525,38,101,1309519461⟩,403,1204,24,251,h403_24,139002155,cv403_24⟩,
  ⟨⟨7525,7550,38,101,1350931141⟩,403,1208,24,251,h403_24,147967024,cv403_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid54 : batch54.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch55 : List Packet := [
  ⟨⟨7550,7575,38,102,1277090347⟩,407,1212,24,255,h407_24,157510077,cv407_24⟩,
  ⟨⟨7575,7600,38,102,1317918962⟩,407,1216,24,255,h407_24,167668605,cv407_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid55 : batch55.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch56 : List Packet := [
  ⟨⟨7600,7625,38,102,1359170001⟩,407,1220,24,255,h407_24,178482300,cv407_24⟩,
  ⟨⟨7625,7650,38,103,1309348299⟩,411,1224,24,259,h411_24,189993420,cv411_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid56 : batch56.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch57 : List Packet := [
  ⟨⟨7650,7675,38,103,1350215410⟩,411,1228,24,259,h411_24,202246943,cv411_24⟩,
  ⟨⟨7675,7700,38,103,1391435550⟩,411,1232,24,259,h411_24,215290750,cv411_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid57 : batch57.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch58 : List Packet := [
  ⟨⟨7700,7725,38,104,1297722023⟩,415,1236,24,263,h415_24,229175810,cv415_24⟩,
  ⟨⟨7725,7750,38,104,1338088943⟩,415,1240,24,263,h415_24,243956380,cv415_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid58 : batch58.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch59 : List Packet := [
  ⟨⟨7750,7775,38,104,1378901222⟩,415,1244,24,263,h415_24,259690215,cv415_24⟩,
  ⟨⟨7775,7800,38,105,1344787456⟩,419,1248,24,267,h419_24,276438795,cv419_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid59 : batch59.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch60 : List Packet := [
  ⟨⟨7800,7825,38,105,1385465477⟩,419,1252,24,267,h419_24,294267566,cv419_24⟩,
  ⟨⟨7825,7850,38,105,1426555835⟩,419,1256,24,267,h419_24,313246193,cv419_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid60 : batch60.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch61 : List Packet := [
  ⟨⟨7850,7875,38,106,1394267677⟩,423,1260,24,271,h423_24,333448837,cv423_24⟩,
  ⟨⟨7875,7900,38,106,1435254795⟩,423,1264,24,271,h423_24,354954439,cv423_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid61 : batch61.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch62 : List Packet := [
  ⟨⟨7900,7925,38,106,1476619576⟩,423,1268,24,271,h423_24,377847034,cv423_24⟩,
  ⟨⟨7925,7950,38,107,1427673459⟩,427,1272,24,275,h427_24,402216074,cv427_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid62 : batch62.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch63 : List Packet := [
  ⟨⟨7950,7975,38,107,1468756488⟩,427,1276,24,275,h427_24,428156782,cv427_24⟩,
  ⟨⟨7975,8000,38,107,1510217762⟩,427,1280,24,275,h427_24,455770522,cv427_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid63 : batch63.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch64 : List Packet := [
  ⟨⟨8000,8025,38,108,1433842227⟩,431,1284,24,279,h431_24,485165195,cv431_24⟩,
  ⟨⟨8025,8050,38,108,1474625669⟩,431,1288,24,279,h431_24,516455662,cv431_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid64 : batch64.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch65 : List Packet := [
  ⟨⟨8050,8075,38,108,1515819197⟩,431,1292,24,279,h431_24,549764190,cv431_24⟩,
  ⟨⟨8075,8100,38,109,1451263078⟩,435,1296,24,283,h435_24,585220934,cv435_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid65 : batch65.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch66 : List Packet := [
  ⟨⟨8100,8125,38,109,1491970833⟩,435,1300,24,283,h435_24,622964442,cv435_24⟩,
  ⟨⟨8125,8150,38,109,1533029120⟩,435,1304,24,283,h435_24,663142196,cv435_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid66 : batch66.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch67 : List Packet := [
  ⟨⟨8150,8175,38,110,1489299999⟩,439,1308,24,287,h439_24,705911193,cv439_24⟩,
  ⟨⟨8175,8200,38,110,1530127157⟩,439,1312,24,287,h439_24,751438554,cv439_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid67 : batch67.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch68 : List Packet := [
  ⟨⟨8200,8225,38,110,1571298058⟩,439,1316,24,287,h439_24,799902177,cv439_24⟩,
  ⟨⟨8225,8250,38,111,1518795540⟩,443,1320,24,291,h443_24,851491435,cv443_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid68 : batch68.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch69 : List Packet := [
  ⟨⟨8250,8275,38,111,1559622583⟩,443,1324,24,291,h443_24,906407915,cv443_24⟩,
  ⟨⟨8275,8300,38,111,1600805009⟩,443,1328,24,291,h443_24,964866203,cv443_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid69 : batch69.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch70 : List Packet := [
  ⟨⟨8300,8325,38,112,1534508403⟩,447,1332,24,295,h447_24,1027094726,cv447_24⟩,
  ⟨⟨8325,8350,38,112,1575228195⟩,447,1336,24,295,h447_24,1093336645,cv447_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid70 : batch70.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch71 : List Packet := [
  ⟨⟨8350,8375,38,112,1616287833⟩,447,1340,24,295,h447_24,1163850800,cv447_24⟩,
  ⟨⟨8375,8400,38,113,1572678947⟩,451,1344,24,291,h451_24,1238912728,cv451_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid71 : batch71.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch72 : List Packet := [
  ⟨⟨8400,8425,40,116,1242005787⟩,463,1348,24,291,h463_24,1318815734,cv463_24⟩,
  ⟨⟨8425,8450,40,116,1280737934⟩,463,1352,24,291,h463_24,1403872041,cv463_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid72 : batch72.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch73 : List Packet := [
  ⟨⟨8450,8475,40,116,1319902940⟩,463,1356,24,291,h463_24,1494414009,cv463_24⟩,
  ⟨⟨8475,8500,40,116,1359464303⟩,463,1360,24,291,h463_24,1590795432,cv463_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid73 : batch73.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch74 : List Packet := [
  ⟨⟨8500,8525,40,116,1399416423⟩,463,1364,24,291,h463_24,1693392923,cv463_24⟩,
  ⟨⟨8525,8550,40,116,1439742664⟩,463,1368,24,291,h463_24,1802607383,cv463_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid74 : batch74.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch75 : List Packet := [
  ⟨⟨8550,8575,40,116,1480461970⟩,463,1372,24,291,h463_24,1918865571,cv463_24⟩,
  ⟨⟨8575,8600,40,116,1521537866⟩,463,1376,24,291,h463_24,2042621767,cv463_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid75 : batch75.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch76 : List Packet := [
  ⟨⟨8600,8625,40,118,1366326252⟩,471,1380,24,279,h471_24,2174359553,cv471_24⟩,
  ⟨⟨8625,8650,40,119,1296308764⟩,475,1384,24,283,h475_24,2314593696,cv475_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid76 : batch76.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch77 : List Packet := [
  ⟨⟨8650,8675,40,119,1334919648⟩,475,1388,24,283,h475_24,2463872164,cv475_24⟩,
  ⟨⟨8675,8700,40,119,1373921880⟩,475,1392,24,283,h475_24,2622778266,cv475_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid77 : batch77.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch78 : List Packet := [
  ⟨⟨8700,8725,40,120,1341727474⟩,479,1396,24,283,h479_24,2791932931,cv479_24⟩,
  ⟨⟨8725,8750,40,120,1380648089⟩,479,1400,24,283,h479_24,2971997135,cv479_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid78 : batch78.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch79 : List Packet := [
  ⟨⟨8750,8775,40,121,1332049309⟩,483,1404,24,287,h483_24,3163674482,cv483_24⟩,
  ⟨⟨8775,8800,40,121,1370671192⟩,483,1408,24,287,h483_24,3367713956,cv483_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid79 : batch79.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch80 : List Packet := [
  ⟨⟨8800,8825,40,121,1409664615⟩,483,1412,24,287,h483_24,3584912846,cv483_24⟩,
  ⟨⟨8825,8850,40,122,1358794207⟩,487,1416,24,291,h487_24,3816119860,cv487_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid80 : batch80.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch81 : List Packet := [
  ⟨⟨8850,8875,40,122,1397448957⟩,487,1420,24,291,h487_24,4062238445,cv487_24⟩,
  ⟨⟨8875,8900,40,122,1436458510⟩,487,1424,24,291,h487_24,4324230316,cv487_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid81 : batch81.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch82 : List Packet := [
  ⟨⟨8900,8925,40,123,1371637817⟩,491,1428,24,295,h491_24,4603119211,cv491_24⟩,
  ⟨⟨8925,8950,40,123,1410173780⟩,491,1432,24,295,h491_24,4899994893,cv491_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid82 : batch82.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch83 : List Packet := [
  ⟨⟨8950,8975,40,123,1449077141⟩,491,1436,24,295,h491_24,5216017413,cv491_24⟩,
  ⟨⟨8975,9000,40,124,1413791104⟩,495,1440,24,299,h495_24,5552421634,cv495_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid83 : batch83.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch84 : List Packet := [
  ⟨⟨9000,9025,40,124,1452567787⟩,495,1444,24,299,h495_24,5910522063,cv495_24⟩,
  ⟨⟨9025,9050,40,124,1491692364⟩,495,1448,24,299,h495_24,6291717985,cv495_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid84 : batch84.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch85 : List Packet := [
  ⟨⟨9050,9075,40,125,1427316632⟩,499,1452,24,303,h499_24,6697498932,cv499_24⟩,
  ⟨⟨9075,9100,40,125,1465975213⟩,499,1456,24,303,h499_24,7129450502,cv499_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid85 : batch85.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch86 : List Packet := [
  ⟨⟨9100,9125,40,125,1504974141⟩,499,1460,24,303,h499_24,7589260554,cv499_24⟩,
  ⟨⟨9125,9150,40,126,1466175195⟩,503,1464,24,307,h503_24,8078725807,cv503_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid86 : batch86.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch87 : List Packet := [
  ⟨⟨9150,9175,40,126,1504996821⟩,503,1468,24,307,h503_24,8599758857,cv503_24⟩,
  ⟨⟨9175,9200,40,126,1544155765⟩,503,1472,24,307,h503_24,9154395651,cv503_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid87 : batch87.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch88 : List Packet := [
  ⟨⟨9200,9225,40,127,1476104665⟩,507,1476,24,311,h507_24,9744803446,cv507_24⟩,
  ⟨⟨9225,9250,40,127,1514781362⟩,507,1480,24,311,h507_24,10373289271,cv507_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid88 : batch88.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch89 : List Packet := [
  ⟨⟨9250,9275,40,127,1553780666⟩,507,1484,24,311,h507_24,11042308950,cv507_24⟩,
  ⟨⟨9275,9300,40,128,1501157752⟩,511,1488,24,315,h511_24,11754476691,cv511_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid89 : batch89.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch90 : List Packet := [
  ⟨⟨9300,9325,40,128,1539848494⟩,511,1492,24,315,h511_24,12512575305,cv511_24⟩,
  ⟨⟨9325,9350,40,128,1578854691⟩,511,1496,24,315,h511_24,13319567079,cv511_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid90 : batch90.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch91 : List Packet := [
  ⟨⟨9350,9375,40,129,1532472846⟩,515,1500,24,319,h515_24,14178605351,cv515_24⟩,
  ⟨⟨9375,9400,40,129,1571238488⟩,515,1504,24,319,h515_24,15093046831,cv515_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid91 : batch91.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch92 : List Packet := [
  ⟨⟨9400,9425,40,129,1610308570⟩,515,1508,24,319,h515_24,16066464720,cv515_24⟩,
  ⟨⟨9425,9450,40,130,1567440783⟩,519,1512,24,319,h519_24,17102662669,cv519_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid92 : batch92.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch93 : List Packet := [
  ⟨⟨9450,9475,40,130,1606305724⟩,519,1516,24,319,h519_24,18205689644,cv519_24⟩,
  ⟨⟨9475,9500,40,131,1554734448⟩,523,1520,24,323,h523_24,19379855747,cv523_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid93 : batch93.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch94 : List Packet := [
  ⟨⟨9500,9525,40,131,1593417231⟩,523,1524,24,323,h523_24,20629749057,cv523_24⟩,
  ⟨⟨9525,9550,40,131,1632413145⟩,523,1528,24,323,h523_24,21960253560,cv523_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid94 : batch94.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch95 : List Packet := [
  ⟨⟨9550,9575,40,132,1577409621⟩,527,1532,24,323,h527_24,23376568231,cv527_24⟩,
  ⟨⟨9575,9600,40,132,1616114417⟩,527,1536,24,323,h527_24,24884227351,cv527_24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid95 : batch95.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch96 : List Packet := [
  ⟨⟨9600,9650,45,132,1660449050⟩,527,1544,30,311,h527_30,26489122129,cv527_30⟩,
  ⟨⟨9650,9700,45,133,1643164952⟩,531,1552,30,311,h531_30,30016107764,cv531_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid96 : batch96.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch97 : List Packet := [
  ⟨⟨9700,9750,45,134,1639420299⟩,535,1560,30,319,h535_30,34012706080,cv535_30⟩,
  ⟨⟨9750,9800,45,134,1722212699⟩,535,1568,30,319,h535_30,38541445279,cv535_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid97 : batch97.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch98 : List Packet := [
  ⟨⟨9800,9850,45,135,1702338242⟩,539,1576,30,319,h539_30,43673179097,cv539_30⟩,
  ⟨⟨9850,9900,45,136,1690240757⟩,543,1584,30,327,h543_30,49488195335,cv543_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid98 : batch98.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch99 : List Packet := [
  ⟨⟨9900,9950,45,136,1773266451⟩,543,1592,30,327,h543_30,56077471988,cv543_30⟩,
  ⟨⟨9950,10000,45,137,1761019717⟩,547,1600,30,327,h547_30,63544100636,cv547_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid99 : batch99.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch100 : List Packet := [
  ⟨⟨10000,10050,45,138,1745146640⟩,551,1608,30,335,h551_30,72004899337,cv551_30⟩,
  ⟨⟨10050,10100,45,138,1828281310⟩,551,1616,30,335,h551_30,81592240297,cv551_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid100 : batch100.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch101 : List Packet := [
  ⟨⟨10100,10150,45,139,1817314370⟩,555,1624,30,335,h555_30,92456120875,cv555_30⟩,
  ⟨⟨10150,10200,45,140,1804607552⟩,559,1632,30,335,h559_30,104766510346,cv559_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid101 : batch101.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch102 : List Packet := [
  ⟨⟨10200,10250,45,141,1792294864⟩,563,1640,30,343,h563_30,118716009132,cv563_30⟩,
  ⟨⟨10250,10300,45,141,1875526397⟩,563,1648,30,343,h563_30,134522862102,cv563_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid102 : batch102.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch103 : List Packet := [
  ⟨⟨10300,10350,45,142,1856626794⟩,567,1656,30,343,h567_30,152434373093,cv567_30⟩,
  ⟨⟨10350,10400,45,143,1856840112⟩,571,1664,30,351,h571_30,172730774065,cv571_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid103 : batch103.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch104 : List Packet := [
  ⟨⟨10400,10450,45,143,1940494942⟩,571,1672,30,351,h571_30,195729609428,cv571_30⟩,
  ⟨⟨10450,10500,45,144,1914178835⟩,575,1680,30,351,h575_30,221790704143,cv575_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid104 : batch104.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch105 : List Packet := [
  ⟨⟨10500,10550,45,145,1909782758⟩,579,1688,30,359,h579_30,251321793304,cv579_30⟩,
  ⟨⟨10550,10600,45,145,1992957819⟩,579,1696,30,359,h579_30,284784901305,cv579_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid105 : batch105.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch106 : List Packet := [
  ⟨⟨10600,10650,45,146,1973150169⟩,583,1704,30,359,h583_30,322703570371,cv583_30⟩,
  ⟨⟨10650,10700,45,147,1956505257⟩,587,1712,30,367,h587_30,365671051565,cv587_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid106 : batch106.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch107 : List Packet := [
  ⟨⟨10700,10750,45,147,2039504516⟩,587,1720,30,367,h587_30,414359586412,cv587_30⟩,
  ⟨⟨10750,10800,45,148,2026469190⟩,591,1728,30,367,h591_30,469530924356,cv591_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid107 : batch107.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch108 : List Packet := [
  ⟨⟨10800,10850,47,149,1946032733⟩,595,1736,30,367,h595_30,532048240601,cv595_30⟩,
  ⟨⟨10850,10900,47,149,2030138010⟩,595,1744,30,367,h595_30,602889640794,cv595_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid108 : batch108.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch109 : List Packet := [
  ⟨⟨10900,10950,47,150,2028430979⟩,599,1752,30,367,h599_30,683163463836,cv599_30⟩,
  ⟨⟨10950,11000,47,151,2006714279⟩,603,1760,30,367,h603_30,774125622238,cv603_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid109 : batch109.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch110 : List Packet := [
  ⟨⟨11000,11050,47,152,1991849420⟩,607,1768,30,375,h607_30,877199251318,cv607_30⟩,
  ⟨⟨11050,11100,47,152,2075362879⟩,607,1776,30,375,h607_30,993996974663,cv607_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid110 : batch110.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch111 : List Packet := [
  ⟨⟨11100,11150,47,153,2059497927⟩,611,1784,30,375,h611_30,1126346134192,cv611_30⟩,
  ⟨⟨11150,11200,47,154,2045416248⟩,615,1792,30,383,h615_30,1276317379578,cv615_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid111 : batch111.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch112 : List Packet := [
  ⟨⟨11200,11250,47,154,2128728332⟩,615,1800,30,383,h615_30,1446257064291,cv615_30⟩,
  ⟨⟨11250,11300,47,155,2112164617⟩,619,1808,30,383,h619_30,1638823955138,cv619_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid112 : batch112.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch113 : List Packet := [
  ⟨⟨11300,11350,47,156,2104672891⟩,623,1816,30,391,h623_30,1857030829614,cv623_30⟩,
  ⟨⟨11350,11400,47,156,2187826881⟩,623,1824,30,391,h623_30,2104291611875,cv623_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid113 : batch113.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch114 : List Packet := [
  ⟨⟨11400,11450,47,157,2176000961⟩,627,1832,30,391,h627_30,2384474784797,cv627_30⟩,
  ⟨⟨11450,11500,47,158,2167948454⟩,631,1840,30,399,h631_30,2701963913770,cv631_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid114 : batch114.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch115 : List Packet := [
  ⟨⟨11500,11550,47,158,2251293984⟩,631,1848,30,399,h631_30,3061726229131,cv631_30⟩,
  ⟨⟨11550,11600,47,159,2236984270⟩,635,1856,30,399,h635_30,3469390340254,cv635_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid115 : batch115.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private def batch116 : List Packet := [
  ⟨⟨11600,11650,50,160,2157499006⟩,639,1864,30,387,h639_30,3931334297144,cv639_30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
private theorem paid116 : batch116.all verified = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
def packets : List Packet :=
  batch0 ++
  batch1 ++
  batch2 ++
  batch3 ++
  batch4 ++
  batch5 ++
  batch6 ++
  batch7 ++
  batch8 ++
  batch9 ++
  batch10 ++
  batch11 ++
  batch12 ++
  batch13 ++
  batch14 ++
  batch15 ++
  batch16 ++
  batch17 ++
  batch18 ++
  batch19 ++
  batch20 ++
  batch21 ++
  batch22 ++
  batch23 ++
  batch24 ++
  batch25 ++
  batch26 ++
  batch27 ++
  batch28 ++
  batch29 ++
  batch30 ++
  batch31 ++
  batch32 ++
  batch33 ++
  batch34 ++
  batch35 ++
  batch36 ++
  batch37 ++
  batch38 ++
  batch39 ++
  batch40 ++
  batch41 ++
  batch42 ++
  batch43 ++
  batch44 ++
  batch45 ++
  batch46 ++
  batch47 ++
  batch48 ++
  batch49 ++
  batch50 ++
  batch51 ++
  batch52 ++
  batch53 ++
  batch54 ++
  batch55 ++
  batch56 ++
  batch57 ++
  batch58 ++
  batch59 ++
  batch60 ++
  batch61 ++
  batch62 ++
  batch63 ++
  batch64 ++
  batch65 ++
  batch66 ++
  batch67 ++
  batch68 ++
  batch69 ++
  batch70 ++
  batch71 ++
  batch72 ++
  batch73 ++
  batch74 ++
  batch75 ++
  batch76 ++
  batch77 ++
  batch78 ++
  batch79 ++
  batch80 ++
  batch81 ++
  batch82 ++
  batch83 ++
  batch84 ++
  batch85 ++
  batch86 ++
  batch87 ++
  batch88 ++
  batch89 ++
  batch90 ++
  batch91 ++
  batch92 ++
  batch93 ++
  batch94 ++
  batch95 ++
  batch96 ++
  batch97 ++
  batch98 ++
  batch99 ++
  batch100 ++
  batch101 ++
  batch102 ++
  batch103 ++
  batch104 ++
  batch105 ++
  batch106 ++
  batch107 ++
  batch108 ++
  batch109 ++
  batch110 ++
  batch111 ++
  batch112 ++
  batch113 ++
  batch114 ++
  batch115 ++
  batch116

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
theorem packet_rows : packets.map Packet.r = rows := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
theorem verified_all : packets.all verified = true := by
  simp only [packets,List.all_append,Bool.true_and,paid0,paid1,paid2,paid3,paid4,paid5,paid6,paid7,paid8,paid9,paid10,paid11,paid12,paid13,paid14,paid15,paid16,paid17,paid18,paid19,paid20,paid21,paid22,paid23,paid24,paid25,paid26,paid27,paid28,paid29,paid30,paid31,paid32,paid33,paid34,paid35,paid36,paid37,paid38,paid39,paid40,paid41,paid42,paid43,paid44,paid45,paid46,paid47,paid48,paid49,paid50,paid51,paid52,paid53,paid54,paid55,paid56,paid57,paid58,paid59,paid60,paid61,paid62,paid63,paid64,paid65,paid66,paid67,paid68,paid69,paid70,paid71,paid72,paid73,paid74,paid75,paid76,paid77,paid78,paid79,paid80,paid81,paid82,paid83,paid84,paid85,paid86,paid87,paid88,paid89,paid90,paid91,paid92,paid93,paid94,paid95,paid96,paid97,paid98,paid99,paid100,paid101,paid102,paid103,paid104,paid105,paid106,paid107,paid108,paid109,paid110,paid111,paid112,paid113,paid114,paid115,paid116]
end SignedReflection.Reciprocal.Micro
end

/- Chen.Estimates.Early.ReciprocalMicroFact -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SpectralChen.Resolvent.Finite (prec lower prec_pos lower_le)
open SpectralChen.Intervals.Rows (B V tripleWeight)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
private lemma scale_final {m N b v E t X U : ℝ} (hb : 0 ≤ b) (hm : 0 < m)
    (hN : m ≤ N) (hE : 0 < E) (ht : 1 ≤ t)
    (hh : 6*b*(28*E^3+X*m) ≤ 1600*m*E*v*U) :
    b/400*7 + b/400/4*(N/E^3*(t*X)) ≤ N*(v/E*t)/6*(U/E) := by
  have ht' : 0 < t := by linarith
  have hp : 0 < N := hm.trans_le hN
  have hh' : b/400*7 + b/400/4*(m/E^3*X) ≤ m*(v/E)/6*(U/E) := by
    field_simp
    linarith
  have h0 : 1 ≤ N/m*t := one_le_mul_of_one_le_of_one_le ((one_le_div hm).mpr hN) ht
  apply le_trans (b:=N/m*t*(b/400*7 + b/400/4*(m/E^3*X)))
  · rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) h0) (le_of_eq (by field_simp))
  exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ N/m*t)).trans_eq (by field_simp)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
theorem for_packet (G : GRH) (p : Packet) (hk : verified p = true) (N : ℕ) (hn : 0 < N)
    (ha : (p.r.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.r.hi:ℝ)/400) :
    tripleWeight .first N (exp ((p.r.iz:ℝ)/16)) (exp ((p.r.iy:ℝ)/16)) ≤
      B .first N (exp ((p.r.iz:ℝ)/16)) * ((p.r.m:ℝ)/10000000000) := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hi,hz,hy,hb',hY,hD,hA,hq,hl,hs,hc,hc',hd,hd',hm,hm',hsafe⟩,h₁⟩,h₂⟩ := hk
  have hpos : (25:ℝ)/12 < p.r.hi/400 := by
    linarith only [show (1000:ℝ) ≤ p.r.hi by exact_mod_cast hb']
  let c : Cell := ⟨p.r.iz/16,p.r.iy/16,p.r.hi/400,1/64,by norm_num,hpos,
    div_le_div_of_nonneg_right (by exact_mod_cast hy) (by norm_num)⟩
  have hD' : (p.d:ℝ)*400 = 64*p.r.hi := by exact_mod_cast hD
  have hA' : (p.d:ℝ)*400 ≤ 64*p.r.lo + 800*p.step := by exact_mod_cast hA
  have hg : GridBox c p.z p.y p.d 1 := by
    refine ⟨hz,p.verified.low,?_,?_,?_,?_,by omega,hq⟩
    · simp [c,Packet.z]; ring
    · dsimp [c]
      linarith only [show (p.y:ℝ)+1=4*p.r.iy by exact_mod_cast hY]
    · dsimp [c]; linarith only [hD']
    · dsimp [c]; norm_num
  have hw : ∃ D, D ≤ p.d ∧ p.enough D = true ∧
      Window c N D (p.step+3) (if p.c=24 then w24 else w30) := by
    have hp' : c.b ≤ (p.c:ℝ) := by
      dsimp [c];linarith only [show (p.r.hi:ℝ) ≤ p.c*400 by exact_mod_cast hc']
    have hwin : ∃ C T : ℕ, c.b ≤ C ∧
        Prices C (p.step+3) T (if p.c=24 then w24 else w30) := by
      rcases hc with he|he
      · exact ⟨24,32,by simpa [he] using hp',by simpa [Packet.step,he] using prices24⟩
      · exact ⟨30,33,by simpa [he] using hp',by simpa [Packet.step,he] using prices30⟩
    rcases le_total (p.d:ℝ) (64*log N + p.step) with h|h
    · exact ⟨p.d,le_rfl,h₁,by push_cast; linarith only [h],by linarith only [hD',hb],hwin⟩
    · refine ⟨p.d-p.step,by omega,h₂,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub hs] <;> push_cast <;> linarith only [h,hA',ha]
  obtain ⟨D,hD,hfit,hw⟩ := hw
  have hu := actual G hg hw hn hD hl p.verified hd hd' hsafe
  have ht := c.nonnegative_test (N:=N) hb (by norm_num : (0:ℝ) ≤ 7)
    (fun i => by unfold test; split <;> norm_num) (target c N)
  have he : (p.minN:ℝ) ≤ N := by
    have hm'' : (p.minN:ℝ)*prec ≤ lower p.r.lo 400 := by exact_mod_cast hm'
    have hl' := hm''.trans (lower_le p.r.lo (by decide : 0 < (400:ℕ)))
    rw [Nat.cast_ofNat,mul_comm (p.minN:ℝ)] at hl'
    exact (le_of_mul_le_mul_left hl' prec_pos).trans
      ((le_log_iff_exp_le (by positivity : 0 < (N:ℝ))).mp ha)
  have hcost : 6*p.r.hi*(28*E^3+p.pay D*p.minN) ≤ 1600*p.minN*E*vbase p.r.iz*p.r.m :=
    of_decide_eq_true hfit
  have hw' := scale_final (b:=p.r.hi) (v:=vbase p.r.iz) (X:=p.pay D) (U:=p.r.m)
    (by positivity) (by exact_mod_cast hm) he E_pos
    (show 1 ≤ (score N:ℝ)/15 by rw [one_le_div (by norm_num)]; exact_mod_cast (score_range N).1)
    (by exact_mod_cast hcost)
  have hfin := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vbase_lower N hi) (Nat.cast_nonneg (α:=ℝ) N))
    (by norm_num : (0:ℝ) ≤ 6)) (by positivity : (0:ℝ) ≤ p.r.m/(E:ℝ))
  rw [mul_div_assoc _ (score N:ℝ) 15] at hfin
  exact (ht.trans (add_le_add le_rfl hu)).trans (hw'.trans hfin)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32768 in
theorem reflected (G : GRH) {r : Row} (hr : r ∈ rows) (N : ℕ) (hn : 0 < N)
    (ha : (r.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (r.hi:ℝ)/400) :
    tripleWeight .first N (exp ((r.iz:ℝ)/16)) (exp ((r.iy:ℝ)/16)) ≤
      B .first N (exp ((r.iz:ℝ)/16)) * ((r.m:ℝ)/10000000000) := by
  rw [←packet_rows] at hr
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hr
  subst r
  exact for_packet G p (List.all_eq_true.mp verified_all p hp) N hn ha hb

end SignedReflection.Reciprocal.Micro
end
end
