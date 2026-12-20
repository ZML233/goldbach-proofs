import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part00
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part05
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part06
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part07
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part08
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part09
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows598Part11

namespace Landau.Cells592to607.C598

open Landau

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (ht : xs = ys) :
    a :: xs = b :: ys := by rw [h, ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tripleTotal :
    weightedTripleLower 1200 300 598 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 598 - 3) (72 * 1200 * 300)) = 1128295186406 := by
  let lengths : List Nat := [26, 10, 8, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let values : List Nat := [3219362093, 4659382664, 5627447569, 5425308866, 6548261533, 6380446262, 7270143004, 6485165154, 7090833559, 7693147463, 8290444163, 6606210837, 6935940612, 7262533953, 7585784410, 7905473449, 8221440011, 8533505976, 8841547696, 9144378281, 6258672507, 6383547950, 6504061601, 6620331802, 6732336997, 6840101383, 6943659759, 7043046416, 7138184337, 7229196681, 7316002258, 7398548809, 7476908137, 7551013556, 7620935848, 7686992840, 7749121833, 7807184859, 7861268425, 7911407293, 7957669206, 8000056274, 8038667142, 8073485907, 8104589403, 8132017551, 8213820279, 4158400106, 4192409862, 4226226990, 4259804692, 4293179005, 4326302626, 4359225676, 4391910946, 4424394075, 4456626957, 4488659776, 4520451354, 4552043469, 4583389984, 4614532369, 4645435529, 4676137139, 4706597048, 4736852398, 4766868757, 4796681617, 4826254629, 4855619146, 4884743935, 4913664654, 4942347628, 4970823989, 4999061700, 5027094571, 5054888741, 5082480305, 5109827532, 5136973926, 5163895770, 5190632405, 5217141172, 5243468477, 5269570020, 5295483028, 5321165811, 5346664421, 5371941567, 5397027324, 5421903244, 5446608301, 5471110817, 5495442341, 5519555718, 5543500577, 5567238060, 5590811375, 5614168326, 5637366212, 5660368713, 5683216421, 5705872099, 5728363331, 5750658678, 5772796183, 5794743712, 5816534880, 5838140502, 5859603145, 5880885243, 5902024777, 5922979225, 5943784933, 5964411077, 5984891646, 6005202386, 6025378237, 6045381761, 6065250746, 6084949739, 6104512575, 6123905595, 6143167376, 6162268757, 6181246669, 6200065461, 6218757444, 6237287600, 6255689914, 6273935316, 6292064783, 6310044659, 6327905785, 6345612992, 6363205584, 6380647725, 6386250188, 6392073333, 6398091185, 6404276552, 6410677876, 6417265306, 6424072419, 6431079428, 6438326789, 6445759669, 6453372961, 6461132498, 6469079223, 6477191972, 6485510666, 6494006474, 6502712359, 6511549808, 6520546195, 6529676739, 6538981017, 6548427749, 6558060625, 6567846515, 6577781605, 6587840691, 6598062282, 6608412162, 6618929630, 6629583923, 6640402353, 6651323016, 6662388618, 6673567315, 6684896838, 6696348855, 6707957146, 6719653153, 6731471940, 6743380547, 6755424206, 6767576141, 6779873632, 6792258160, 6804767414, 6817370859]
  have blocks : chunkSums (fun index => weightedTripleRowTerm 1200 300 598 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 598 - 3) (72 * 1200 * 300)) (index + 1)) lengths 0 = values :=
    consEq triple0 ( consEq triple26 ( consEq triple36 ( consEq triple44 ( consEq triple50 ( consEq triple56 ( consEq triple61 ( consEq triple66 ( consEq triple70 ( consEq triple74 ( consEq triple78 ( consEq triple82 ( consEq triple85 ( consEq triple88 ( consEq triple91 ( consEq triple94 ( consEq triple97 ( consEq triple100 ( consEq triple103 ( consEq triple106 ( consEq triple109 ( consEq triple111 ( consEq triple113 ( consEq triple115 ( consEq triple117 ( consEq triple119 ( consEq triple121 ( consEq triple123 ( consEq triple125 ( consEq triple127 ( consEq triple129 ( consEq triple131 ( consEq triple133 ( consEq triple135 ( consEq triple137 ( consEq triple139 ( consEq triple141 ( consEq triple143 ( consEq triple145 ( consEq triple147 ( consEq triple149 ( consEq triple151 ( consEq triple153 ( consEq triple155 ( consEq triple157 ( consEq triple159 ( consEq triple161 ( consEq triple163 ( consEq triple164 ( consEq triple165 ( consEq triple166 ( consEq triple167 ( consEq triple168 ( consEq triple169 ( consEq triple170 ( consEq triple171 ( consEq triple172 ( consEq triple173 ( consEq triple174 ( consEq triple175 ( consEq triple176 ( consEq triple177 ( consEq triple178 ( consEq triple179 ( consEq triple180 ( consEq triple181 ( consEq triple182 ( consEq triple183 ( consEq triple184 ( consEq triple185 ( consEq triple186 ( consEq triple187 ( consEq triple188 ( consEq triple189 ( consEq triple190 ( consEq triple191 ( consEq triple192 ( consEq triple193 ( consEq triple194 ( consEq triple195 ( consEq triple196 ( consEq triple197 ( consEq triple198 ( consEq triple199 ( consEq triple200 ( consEq triple201 ( consEq triple202 ( consEq triple203 ( consEq triple204 ( consEq triple205 ( consEq triple206 ( consEq triple207 ( consEq triple208 ( consEq triple209 ( consEq triple210 ( consEq triple211 ( consEq triple212 ( consEq triple213 ( consEq triple214 ( consEq triple215 ( consEq triple216 ( consEq triple217 ( consEq triple218 ( consEq triple219 ( consEq triple220 ( consEq triple221 ( consEq triple222 ( consEq triple223 ( consEq triple224 ( consEq triple225 ( consEq triple226 ( consEq triple227 ( consEq triple228 ( consEq triple229 ( consEq triple230 ( consEq triple231 ( consEq triple232 ( consEq triple233 ( consEq triple234 ( consEq triple235 ( consEq triple236 ( consEq triple237 ( consEq triple238 ( consEq triple239 ( consEq triple240 ( consEq triple241 ( consEq triple242 ( consEq triple243 ( consEq triple244 ( consEq triple245 ( consEq triple246 ( consEq triple247 ( consEq triple248 ( consEq triple249 ( consEq triple250 ( consEq triple251 ( consEq triple252 ( consEq triple253 ( consEq triple254 ( consEq triple255 ( consEq triple256 ( consEq triple257 ( consEq triple258 ( consEq triple259 ( consEq triple260 ( consEq triple261 ( consEq triple262 ( consEq triple263 ( consEq triple264 ( consEq triple265 ( consEq triple266 ( consEq triple267 ( consEq triple268 ( consEq triple269 ( consEq triple270 ( consEq triple271 ( consEq triple272 ( consEq triple273 ( consEq triple274 ( consEq triple275 ( consEq triple276 ( consEq triple277 ( consEq triple278 ( consEq triple279 ( consEq triple280 ( consEq triple281 ( consEq triple282 ( consEq triple283 ( consEq triple284 ( consEq triple285 ( consEq triple286 ( consEq triple287 ( consEq triple288 ( consEq triple289 ( consEq triple290 ( consEq triple291 ( consEq triple292 ( consEq triple293 ( consEq triple294 ( consEq triple295 ( consEq triple296 ( consEq triple297 ( consEq triple298 (Eq.refl [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := weightedTripleLower_eq_chunks 1200 300 598 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 598 - 3) (72 * 1200 * 300)) lengths (by decide)
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tailTotal :
    recursiveTailLower (recursiveAlphaBounds 598 1200) 160 = 446892962656 := by
  let lengths : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let values : List Nat := [22857196803, 22263081386, 21717757889, 21170215568, 20550654287, 20050645520, 19415682890, 18902281380, 18316395258, 17815697630, 17241878693, 16592825470, 15938690883, 15351935736, 14761145936, 14166157676, 13490042250, 12809181077, 12198738057, 11581792822, 10958225860, 10327802356, 9689457037, 9123861647, 8550648198, 7891024543, 7224401073, 6549279476, 5867108764, 5256583655, 4638837980, 3932329504, 3217032319, 2655807336, 1923407592, 1265599899, 604825075, 24733131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have blocks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 598 1200) 160) lengths 0 = values :=
    consEq tail0 ( consEq tail2 ( consEq tail4 ( consEq tail6 ( consEq tail8 ( consEq tail10 ( consEq tail12 ( consEq tail14 ( consEq tail16 ( consEq tail18 ( consEq tail20 ( consEq tail22 ( consEq tail24 ( consEq tail26 ( consEq tail28 ( consEq tail30 ( consEq tail32 ( consEq tail34 ( consEq tail36 ( consEq tail38 ( consEq tail40 ( consEq tail42 ( consEq tail44 ( consEq tail46 ( consEq tail48 ( consEq tail50 ( consEq tail52 ( consEq tail54 ( consEq tail56 ( consEq tail58 ( consEq tail60 ( consEq tail62 ( consEq tail64 ( consEq tail66 ( consEq tail68 ( consEq tail70 ( consEq tail72 ( consEq tail74 ( consEq tail76 ( consEq tail78 ( consEq tail80 ( consEq tail82 ( consEq tail84 ( consEq tail86 ( consEq tail88 ( consEq tail90 ( consEq tail92 ( consEq tail94 ( consEq tail96 ( consEq tail98 ( consEq tail100 ( consEq tail102 ( consEq tail104 ( consEq tail106 ( consEq tail108 ( consEq tail110 ( consEq tail112 ( consEq tail114 ( consEq tail116 ( consEq tail118 ( consEq tail120 ( consEq tail122 ( consEq tail124 ( consEq tail126 ( consEq tail128 ( consEq tail130 ( consEq tail132 ( consEq tail134 ( consEq tail136 ( consEq tail138 ( consEq tail140 ( consEq tail142 ( consEq tail144 ( consEq tail146 ( consEq tail148 ( consEq tail150 ( consEq tail152 ( consEq tail154 ( consEq tail156 ( consEq tail158 (Eq.refl []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := recursiveTailLower_eq_chunks (recursiveAlphaBounds 598 1200) 160 lengths (by decide)
  have active : 0 < (recursiveAlphaBounds 598 1200).gammaMin ∧
      (recursiveAlphaBounds 598 1200).tauMax < (recursiveAlphaBounds 598 1200).aMin := by decide
  rw [if_pos active] at part
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem cell :
    recursiveCellData 1200 300 160 598 = ⟨432845325666, 446892962656, 1363199975908⟩ := by
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 598) ∨ 1200 ≤ 598 + 1) := by decide
  have width : 4 * 1200 + 5 * 598 - 3 ≠ 0 := by decide
  dsimp only [recursiveCellData]
  simp only [if_neg active, if_neg width, tripleTotal, tailTotal]
  decide +kernel

private theorem one (j : Nat) :
    recursiveCertificateDataRange 1200 300 160 j 1 =
      (let c := recursiveCellData 1200 300 160 j
       ⟨0 + c.saving, 0 + c.tail, 0 + c.a3, 0 + (if 0 < c.saving then 1 else 0)⟩) := rfl

theorem value :
    recursiveCertificateDataRange 1200 300 160 598 1 = ⟨432845325666, 446892962656, 1363199975908, 1⟩ := by
  rw [one, cell] <;> decide +kernel

end Landau.Cells592to607.C598
