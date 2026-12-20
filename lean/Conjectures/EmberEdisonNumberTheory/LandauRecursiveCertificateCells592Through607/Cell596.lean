import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part00
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part05
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part06
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part07
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part08
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part09
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows596Part11

namespace Landau.Cells592to607.C596

open Landau

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (ht : xs = ys) :
    a :: xs = b :: ys := by rw [h, ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tripleTotal :
    weightedTripleLower 1200 300 596 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 596 - 3) (72 * 1200 * 300)) = 1116318949366 := by
  let lengths : List Nat := [26, 10, 8, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let values : List Nat := [3168075429, 4587697789, 5542863599, 5348019841, 6464290918, 6305331579, 7190404476, 6416983005, 7014234081, 7607839308, 8196593503, 6530323267, 6855414119, 7177455165, 7496218555, 7811508398, 8123141146, 8430961290, 8734821696, 9032924362, 6181321631, 6303795538, 6421964815, 6535927685, 6645657157, 6751177700, 6852548474, 6949752267, 7042755906, 7131670548, 7216384062, 7296876141, 7373220957, 7445498459, 7513851561, 7578376934, 7638960774, 7695519401, 7748129909, 7796851788, 7841704563, 7882765428, 7920033125, 7953597522, 7983427436, 8023934503, 8146835248, 4124244496, 4157845267, 4191211468, 4224360177, 4257289566, 4290005672, 4322492358, 4354755339, 4386795345, 4418623262, 4450225654, 4481604282, 4512760144, 4543700690, 4574418247, 4604916249, 4635187086, 4665244275, 4695076878, 4724692687, 4754080946, 4783255228, 4812202072, 4840934674, 4869437940, 4897727544, 4925789815, 4953638884, 4981258129, 5008663543, 5035840133, 5062819440, 5089587546, 5116152563, 5142513623, 5168674564, 5194625875, 5220373271, 5245914799, 5271251718, 5296378061, 5321318302, 5346069031, 5370636031, 5395004283, 5419186088, 5443174965, 5466984212, 5490599874, 5514020057, 5537264431, 5560338668, 5583238423, 5605959687, 5628500649, 5650867502, 5673059145, 5695079187, 5716916045, 5738594013, 5760107738, 5781465513, 5802653924, 5823678752, 5844539502, 5865241226, 5885776941, 5906163022, 5926391003, 5946470800, 5966395037, 5986169515, 6005789078, 6025256859, 6044572807, 6063749997, 6082784048, 6101679054, 6120426733, 6139034169, 6157496429, 6175818991, 6194006810, 6212061734, 6229977945, 6247764686, 6265415565, 6282937014, 6300319934, 6311751320, 6317559931, 6323551919, 6329729164, 6336102412, 6342671754, 6349454423, 6356450070, 6363668852, 6371089064, 6378673837, 6386418801, 6394340343, 6402443362, 6410736462, 6419216450, 6427890835, 6436716743, 6445689917, 6454809334, 6464085257, 6473516216, 6483118909, 6492888987, 6502809536, 6512864050, 6523061058, 6533401424, 6543893615, 6554536595, 6565333226, 6576249511, 6587294503, 6598464117, 6609771149, 6621214095, 6632797520, 6644486753, 6656281854, 6668180194, 6680200606, 6692344307, 6704623269, 6717005475, 6729495984, 6742093437, 6754806739]
  have blocks : chunkSums (fun index => weightedTripleRowTerm 1200 300 596 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 596 - 3) (72 * 1200 * 300)) (index + 1)) lengths 0 = values :=
    consEq triple0 ( consEq triple26 ( consEq triple36 ( consEq triple44 ( consEq triple50 ( consEq triple56 ( consEq triple61 ( consEq triple66 ( consEq triple70 ( consEq triple74 ( consEq triple78 ( consEq triple82 ( consEq triple85 ( consEq triple88 ( consEq triple91 ( consEq triple94 ( consEq triple97 ( consEq triple100 ( consEq triple103 ( consEq triple106 ( consEq triple109 ( consEq triple111 ( consEq triple113 ( consEq triple115 ( consEq triple117 ( consEq triple119 ( consEq triple121 ( consEq triple123 ( consEq triple125 ( consEq triple127 ( consEq triple129 ( consEq triple131 ( consEq triple133 ( consEq triple135 ( consEq triple137 ( consEq triple139 ( consEq triple141 ( consEq triple143 ( consEq triple145 ( consEq triple147 ( consEq triple149 ( consEq triple151 ( consEq triple153 ( consEq triple155 ( consEq triple157 ( consEq triple159 ( consEq triple161 ( consEq triple163 ( consEq triple164 ( consEq triple165 ( consEq triple166 ( consEq triple167 ( consEq triple168 ( consEq triple169 ( consEq triple170 ( consEq triple171 ( consEq triple172 ( consEq triple173 ( consEq triple174 ( consEq triple175 ( consEq triple176 ( consEq triple177 ( consEq triple178 ( consEq triple179 ( consEq triple180 ( consEq triple181 ( consEq triple182 ( consEq triple183 ( consEq triple184 ( consEq triple185 ( consEq triple186 ( consEq triple187 ( consEq triple188 ( consEq triple189 ( consEq triple190 ( consEq triple191 ( consEq triple192 ( consEq triple193 ( consEq triple194 ( consEq triple195 ( consEq triple196 ( consEq triple197 ( consEq triple198 ( consEq triple199 ( consEq triple200 ( consEq triple201 ( consEq triple202 ( consEq triple203 ( consEq triple204 ( consEq triple205 ( consEq triple206 ( consEq triple207 ( consEq triple208 ( consEq triple209 ( consEq triple210 ( consEq triple211 ( consEq triple212 ( consEq triple213 ( consEq triple214 ( consEq triple215 ( consEq triple216 ( consEq triple217 ( consEq triple218 ( consEq triple219 ( consEq triple220 ( consEq triple221 ( consEq triple222 ( consEq triple223 ( consEq triple224 ( consEq triple225 ( consEq triple226 ( consEq triple227 ( consEq triple228 ( consEq triple229 ( consEq triple230 ( consEq triple231 ( consEq triple232 ( consEq triple233 ( consEq triple234 ( consEq triple235 ( consEq triple236 ( consEq triple237 ( consEq triple238 ( consEq triple239 ( consEq triple240 ( consEq triple241 ( consEq triple242 ( consEq triple243 ( consEq triple244 ( consEq triple245 ( consEq triple246 ( consEq triple247 ( consEq triple248 ( consEq triple249 ( consEq triple250 ( consEq triple251 ( consEq triple252 ( consEq triple253 ( consEq triple254 ( consEq triple255 ( consEq triple256 ( consEq triple257 ( consEq triple258 ( consEq triple259 ( consEq triple260 ( consEq triple261 ( consEq triple262 ( consEq triple263 ( consEq triple264 ( consEq triple265 ( consEq triple266 ( consEq triple267 ( consEq triple268 ( consEq triple269 ( consEq triple270 ( consEq triple271 ( consEq triple272 ( consEq triple273 ( consEq triple274 ( consEq triple275 ( consEq triple276 ( consEq triple277 ( consEq triple278 ( consEq triple279 ( consEq triple280 ( consEq triple281 ( consEq triple282 ( consEq triple283 ( consEq triple284 ( consEq triple285 ( consEq triple286 ( consEq triple287 ( consEq triple288 ( consEq triple289 ( consEq triple290 ( consEq triple291 ( consEq triple292 ( consEq triple293 ( consEq triple294 ( consEq triple295 ( consEq triple296 ( consEq triple297 ( consEq triple298 (Eq.refl [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := weightedTripleLower_eq_chunks 1200 300 596 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 596 - 3) (72 * 1200 * 300)) lengths (by decide)
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tailTotal :
    recursiveTailLower (recursiveAlphaBounds 596 1200) 160 = 446475285167 := by
  let lengths : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let values : List Nat := [22788865017, 22197276764, 21654920889, 21109919940, 20495312214, 19995719037, 19361156719, 18852162729, 18319970838, 17748076720, 17177752449, 16532994994, 15883164268, 15299945611, 14712707932, 14121289453, 13525527420, 12771773514, 12165796347, 11552671269, 10933038993, 10306910310, 9751595729, 9189646202, 8542203548, 7886705079, 7224780404, 6553993866, 5876685611, 5350251090, 4657134399, 3954817087, 3325748030, 2688111374, 1960691450, 1307308348, 649880341, 48779182, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have blocks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 596 1200) 160) lengths 0 = values :=
    consEq tail0 ( consEq tail2 ( consEq tail4 ( consEq tail6 ( consEq tail8 ( consEq tail10 ( consEq tail12 ( consEq tail14 ( consEq tail16 ( consEq tail18 ( consEq tail20 ( consEq tail22 ( consEq tail24 ( consEq tail26 ( consEq tail28 ( consEq tail30 ( consEq tail32 ( consEq tail34 ( consEq tail36 ( consEq tail38 ( consEq tail40 ( consEq tail42 ( consEq tail44 ( consEq tail46 ( consEq tail48 ( consEq tail50 ( consEq tail52 ( consEq tail54 ( consEq tail56 ( consEq tail58 ( consEq tail60 ( consEq tail62 ( consEq tail64 ( consEq tail66 ( consEq tail68 ( consEq tail70 ( consEq tail72 ( consEq tail74 ( consEq tail76 ( consEq tail78 ( consEq tail80 ( consEq tail82 ( consEq tail84 ( consEq tail86 ( consEq tail88 ( consEq tail90 ( consEq tail92 ( consEq tail94 ( consEq tail96 ( consEq tail98 ( consEq tail100 ( consEq tail102 ( consEq tail104 ( consEq tail106 ( consEq tail108 ( consEq tail110 ( consEq tail112 ( consEq tail114 ( consEq tail116 ( consEq tail118 ( consEq tail120 ( consEq tail122 ( consEq tail124 ( consEq tail126 ( consEq tail128 ( consEq tail130 ( consEq tail132 ( consEq tail134 ( consEq tail136 ( consEq tail138 ( consEq tail140 ( consEq tail142 ( consEq tail144 ( consEq tail146 ( consEq tail148 ( consEq tail150 ( consEq tail152 ( consEq tail154 ( consEq tail156 ( consEq tail158 (Eq.refl []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := recursiveTailLower_eq_chunks (recursiveAlphaBounds 596 1200) 160 lengths (by decide)
  have active : 0 < (recursiveAlphaBounds 596 1200).gammaMin ∧
      (recursiveAlphaBounds 596 1200).tauMax < (recursiveAlphaBounds 596 1200).aMin := by decide
  rw [if_pos active] at part
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem cell :
    recursiveCellData 1200 300 160 596 = ⟨437820377460, 446475285167, 1348575308552⟩ := by
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 596) ∨ 1200 ≤ 596 + 1) := by decide
  have width : 4 * 1200 + 5 * 596 - 3 ≠ 0 := by decide
  dsimp only [recursiveCellData]
  simp only [if_neg active, if_neg width, tripleTotal, tailTotal]
  decide +kernel

private theorem one (j : Nat) :
    recursiveCertificateDataRange 1200 300 160 j 1 =
      (let c := recursiveCellData 1200 300 160 j
       ⟨0 + c.saving, 0 + c.tail, 0 + c.a3, 0 + (if 0 < c.saving then 1 else 0)⟩) := rfl

theorem value :
    recursiveCertificateDataRange 1200 300 160 596 1 = ⟨437820377460, 446475285167, 1348575308552, 1⟩ := by
  rw [one, cell] <;> decide +kernel

end Landau.Cells592to607.C596
