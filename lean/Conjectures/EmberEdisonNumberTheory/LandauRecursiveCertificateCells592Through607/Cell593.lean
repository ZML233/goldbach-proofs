import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part00
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part05
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part06
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part07
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part08
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part09
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows593Part11

namespace Landau.Cells592to607.C593

open Landau

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (ht : xs = ys) :
    a :: xs = b :: ys := by rw [h, ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tripleTotal :
    weightedTripleLower 1200 300 593 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 593 - 3) (72 * 1200 * 300)) = 1097984504834 := by
  let lengths : List Nat := [26, 10, 8, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let values : List Nat := [3092825010, 4482426628, 5418580445, 5236103544, 6342872120, 6196712554, 7075133185, 6315937259, 6900145663, 7480893119, 8057030265, 6417515992, 6735769725, 7051062030, 7363209551, 7671973037, 7977213505, 8278730294, 8576421163, 8867096689, 6066272020, 6185173858, 6299873552, 6410411604, 6516760358, 6618965965, 6717082676, 6811041904, 6900884565, 6986676305, 7068269220, 7145795041, 7219560215, 7289440169, 7355472363, 7417717191, 7475995232, 7530322024, 7580757256, 7627362181, 7670155208, 7709210787, 7744534176, 7776194123, 7804195509, 7885138082, 8020035852, 4060054179, 4093137287, 4125992322, 4158630712, 4191042692, 4223250233, 4255234292, 4286999603, 4318534948, 4349864139, 4380970707, 4411864789, 4442525581, 4472978992, 4503209445, 4533229759, 4563018090, 4592598484, 4621952620, 4651098871, 4680017051, 4708723756, 4737206694, 4765477866, 4793522720, 4821353955, 4848960788, 4876354429, 4903524356, 4930484289, 4957237060, 4983797143, 5010149634, 5036301393, 5062245531, 5087995481, 5113537889, 5138878547, 5164007517, 5188952995, 5213700812, 5238267642, 5262640338, 5286835886, 5310835873, 5334649595, 5358269654, 5381710372, 5404966097, 5428050105, 5450954077, 5473691779, 5496251289, 5518644791, 5540850145, 5562888124, 5584744839, 5606448106, 5627979892, 5649352065, 5670558779, 5691612458, 5712500167, 5733228112, 5753785200, 5774196256, 5794450218, 5814560167, 5834511158, 5854315140, 5873963074, 5893466239, 5912811714, 5932020112, 5951079242, 5970004652, 5988783353, 6007429098, 6025926194, 6044285995, 6062502068, 6080591959, 6098544361, 6116371024, 6134055952, 6151613721, 6169033478, 6186332725, 6203500894, 6214917139, 6220846561, 6226974084, 6233289287, 6239806835, 6246525989, 6253464467, 6260614762, 6267982220, 6275505929, 6283201372, 6291066407, 6299119628, 6307351149, 6315778115, 6324390818, 6333167280, 6342081349, 6351149197, 6360366559, 6369750925, 6379295154, 6389024640, 6398903092, 6408924914, 6419080348, 6429382318, 6439823960, 6450427851, 6461186055, 6472077079, 6483082890, 6494222400, 6505486629, 6516893893, 6528435289, 6540092864, 6551844456, 6563716356, 6575701992, 6587827164, 6600079839, 6612448133, 6624915027, 6637493636, 6650177460, 6662980279]
  have blocks : chunkSums (fun index => weightedTripleRowTerm 1200 300 593 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 593 - 3) (72 * 1200 * 300)) (index + 1)) lengths 0 = values :=
    consEq triple0 ( consEq triple26 ( consEq triple36 ( consEq triple44 ( consEq triple50 ( consEq triple56 ( consEq triple61 ( consEq triple66 ( consEq triple70 ( consEq triple74 ( consEq triple78 ( consEq triple82 ( consEq triple85 ( consEq triple88 ( consEq triple91 ( consEq triple94 ( consEq triple97 ( consEq triple100 ( consEq triple103 ( consEq triple106 ( consEq triple109 ( consEq triple111 ( consEq triple113 ( consEq triple115 ( consEq triple117 ( consEq triple119 ( consEq triple121 ( consEq triple123 ( consEq triple125 ( consEq triple127 ( consEq triple129 ( consEq triple131 ( consEq triple133 ( consEq triple135 ( consEq triple137 ( consEq triple139 ( consEq triple141 ( consEq triple143 ( consEq triple145 ( consEq triple147 ( consEq triple149 ( consEq triple151 ( consEq triple153 ( consEq triple155 ( consEq triple157 ( consEq triple159 ( consEq triple161 ( consEq triple163 ( consEq triple164 ( consEq triple165 ( consEq triple166 ( consEq triple167 ( consEq triple168 ( consEq triple169 ( consEq triple170 ( consEq triple171 ( consEq triple172 ( consEq triple173 ( consEq triple174 ( consEq triple175 ( consEq triple176 ( consEq triple177 ( consEq triple178 ( consEq triple179 ( consEq triple180 ( consEq triple181 ( consEq triple182 ( consEq triple183 ( consEq triple184 ( consEq triple185 ( consEq triple186 ( consEq triple187 ( consEq triple188 ( consEq triple189 ( consEq triple190 ( consEq triple191 ( consEq triple192 ( consEq triple193 ( consEq triple194 ( consEq triple195 ( consEq triple196 ( consEq triple197 ( consEq triple198 ( consEq triple199 ( consEq triple200 ( consEq triple201 ( consEq triple202 ( consEq triple203 ( consEq triple204 ( consEq triple205 ( consEq triple206 ( consEq triple207 ( consEq triple208 ( consEq triple209 ( consEq triple210 ( consEq triple211 ( consEq triple212 ( consEq triple213 ( consEq triple214 ( consEq triple215 ( consEq triple216 ( consEq triple217 ( consEq triple218 ( consEq triple219 ( consEq triple220 ( consEq triple221 ( consEq triple222 ( consEq triple223 ( consEq triple224 ( consEq triple225 ( consEq triple226 ( consEq triple227 ( consEq triple228 ( consEq triple229 ( consEq triple230 ( consEq triple231 ( consEq triple232 ( consEq triple233 ( consEq triple234 ( consEq triple235 ( consEq triple236 ( consEq triple237 ( consEq triple238 ( consEq triple239 ( consEq triple240 ( consEq triple241 ( consEq triple242 ( consEq triple243 ( consEq triple244 ( consEq triple245 ( consEq triple246 ( consEq triple247 ( consEq triple248 ( consEq triple249 ( consEq triple250 ( consEq triple251 ( consEq triple252 ( consEq triple253 ( consEq triple254 ( consEq triple255 ( consEq triple256 ( consEq triple257 ( consEq triple258 ( consEq triple259 ( consEq triple260 ( consEq triple261 ( consEq triple262 ( consEq triple263 ( consEq triple264 ( consEq triple265 ( consEq triple266 ( consEq triple267 ( consEq triple268 ( consEq triple269 ( consEq triple270 ( consEq triple271 ( consEq triple272 ( consEq triple273 ( consEq triple274 ( consEq triple275 ( consEq triple276 ( consEq triple277 ( consEq triple278 ( consEq triple279 ( consEq triple280 ( consEq triple281 ( consEq triple282 ( consEq triple283 ( consEq triple284 ( consEq triple285 ( consEq triple286 ( consEq triple287 ( consEq triple288 ( consEq triple289 ( consEq triple290 ( consEq triple291 ( consEq triple292 ( consEq triple293 ( consEq triple294 ( consEq triple295 ( consEq triple296 ( consEq triple297 ( consEq triple298 (Eq.refl [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := weightedTripleLower_eq_chunks 1200 300 593 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 593 - 3) (72 * 1200 * 300)) lengths (by decide)
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tailTotal :
    recursiveTailLower (recursiveAlphaBounds 593 1200) 160 = 446484498303 := by
  let lengths : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let values : List Nat := [22681092308, 22099975488, 21561669468, 21020334438, 20406036471, 19911164871, 19283481092, 18833980532, 18277279499, 17647978722, 17082866652, 16514265976, 15798950263, 15221478341, 14639982202, 14053895952, 13463495657, 12868620527, 12269230006, 11663116291, 11049921309, 10430438614, 9803530333, 9169460173, 8528790061, 7879969286, 7224227810, 6560703288, 6048513216, 5369674233, 4683386154, 3988446502, 3446769486, 2735012656, 2016211048, 1449275732, 716782557, 84491089, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have blocks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 593 1200) 160) lengths 0 = values :=
    consEq tail0 ( consEq tail2 ( consEq tail4 ( consEq tail6 ( consEq tail8 ( consEq tail10 ( consEq tail12 ( consEq tail14 ( consEq tail16 ( consEq tail18 ( consEq tail20 ( consEq tail22 ( consEq tail24 ( consEq tail26 ( consEq tail28 ( consEq tail30 ( consEq tail32 ( consEq tail34 ( consEq tail36 ( consEq tail38 ( consEq tail40 ( consEq tail42 ( consEq tail44 ( consEq tail46 ( consEq tail48 ( consEq tail50 ( consEq tail52 ( consEq tail54 ( consEq tail56 ( consEq tail58 ( consEq tail60 ( consEq tail62 ( consEq tail64 ( consEq tail66 ( consEq tail68 ( consEq tail70 ( consEq tail72 ( consEq tail74 ( consEq tail76 ( consEq tail78 ( consEq tail80 ( consEq tail82 ( consEq tail84 ( consEq tail86 ( consEq tail88 ( consEq tail90 ( consEq tail92 ( consEq tail94 ( consEq tail96 ( consEq tail98 ( consEq tail100 ( consEq tail102 ( consEq tail104 ( consEq tail106 ( consEq tail108 ( consEq tail110 ( consEq tail112 ( consEq tail114 ( consEq tail116 ( consEq tail118 ( consEq tail120 ( consEq tail122 ( consEq tail124 ( consEq tail126 ( consEq tail128 ( consEq tail130 ( consEq tail132 ( consEq tail134 ( consEq tail136 ( consEq tail138 ( consEq tail140 ( consEq tail142 ( consEq tail144 ( consEq tail146 ( consEq tail148 ( consEq tail150 ( consEq tail152 ( consEq tail154 ( consEq tail156 ( consEq tail158 (Eq.refl []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := recursiveTailLower_eq_chunks (recursiveAlphaBounds 593 1200) 160 lengths (by decide)
  have active : 0 < (recursiveAlphaBounds 593 1200).gammaMin ∧
      (recursiveAlphaBounds 593 1200).tauMax < (recursiveAlphaBounds 593 1200).aMin := by decide
  rw [if_pos active] at part
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem cell :
    recursiveCellData 1200 300 160 593 = ⟨445041981655, 446484498303, 1326197534206⟩ := by
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 593) ∨ 1200 ≤ 593 + 1) := by decide
  have width : 4 * 1200 + 5 * 593 - 3 ≠ 0 := by decide
  dsimp only [recursiveCellData]
  simp only [if_neg active, if_neg width, tripleTotal, tailTotal]
  decide +kernel

private theorem one (j : Nat) :
    recursiveCertificateDataRange 1200 300 160 j 1 =
      (let c := recursiveCellData 1200 300 160 j
       ⟨0 + c.saving, 0 + c.tail, 0 + c.a3, 0 + (if 0 < c.saving then 1 else 0)⟩) := rfl

theorem value :
    recursiveCertificateDataRange 1200 300 160 593 1 = ⟨445041981655, 446484498303, 1326197534206, 1⟩ := by
  rw [one, cell] <;> decide +kernel

end Landau.Cells592to607.C593
