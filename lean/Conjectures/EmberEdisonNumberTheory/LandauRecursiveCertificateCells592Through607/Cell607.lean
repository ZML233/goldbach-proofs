import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part00
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part05
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part06
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part07
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part08
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part09
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows607Part11

namespace Landau.Cells592to607.C607

open Landau

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (ht : xs = ys) :
    a :: xs = b :: ys := by rw [h, ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tripleTotal :
    weightedTripleLower 1200 300 607 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 607 - 3) (72 * 1200 * 300)) = 1187321857104 := by
  let lengths : List Nat := [26, 10, 8, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let values : List Nat := [3462144202, 4998080327, 6026604210, 5797775101, 6957613926, 6746705246, 7659044721, 6812522700, 7443347992, 8084980882, 8722133807, 6955639870, 7306940551, 7654774632, 7998863021, 8339056762, 8675123443, 9006958544, 9334367615, 9657282790, 6614131970, 6750048754, 6881459882, 7008371109, 7130868472, 7248967930, 7362672845, 7472025879, 7577074192, 7677725497, 7774120284, 7866156534, 7953801915, 8037116017, 8116051325, 8190490716, 8260544907, 8326139434, 8387130392, 8443890214, 8496562681, 8545234633, 8589897843, 8630661460, 8667507633, 8700510730, 8729654579, 4374656603, 4410152054, 4445418913, 4480442544, 4515245681, 4549814688, 4584155630, 4618253611, 4652127613, 4685764951, 4719178368, 4752351647, 4785298517, 4818010965, 4850498942, 4882750265, 4914775180, 4946566480, 4978131314, 5009464297, 5040569219, 5071442282, 5102086056, 5132497645, 5162677600, 5192626422, 5222343251, 5251830909, 5281090954, 5310119408, 5338921935, 5367491617, 5395835717, 5423947250, 5451834811, 5479489876, 5506926634, 5534144929, 5561158598, 5587960926, 5614548250, 5640911925, 5667068588, 5693015734, 5718757798, 5744265726, 5769584381, 5794704771, 5819641022, 5844371228, 5868906123, 5893241220, 5917389387, 5941338012, 5965087087, 5988643708, 6012024938, 6035224080, 6058244767, 6081076699, 6103727796, 6126196361, 6148489457, 6170595694, 6192537277, 6214306709, 6235913803, 6257344685, 6278610320, 6299702893, 6320630271, 6341384559, 6361984649, 6382424102, 6402711072, 6422835616, 6442806497, 6462616495, 6482273318, 6501773991, 6521128782, 6540333250, 6559395469, 6578306001, 6597072964, 6615686155, 6634158120, 6652490397, 6670690679, 6688747776, 6706668366, 6711655778, 6716892947, 6722363389, 6728068823, 6733956100, 6740032636, 6746296674, 6752758911, 6759413076, 6766280061, 6773368520, 6780676877, 6788150763, 6795797400, 6803612540, 6811612985, 6819798220, 6828180271, 6836752607, 6845488408, 6854365007, 6863402337, 6872597216, 6881960480, 6891487834, 6901188105, 6911016588, 6920976745, 6931071125, 6941312813, 6951700409, 6962250382, 6972948812, 6983773595, 6994716368, 7005790703, 7016991486, 7028339347, 7039826773, 7051429448, 7063137928, 7074963619, 7086904794, 7098973541, 7111153224]
  have blocks : chunkSums (fun index => weightedTripleRowTerm 1200 300 607 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 607 - 3) (72 * 1200 * 300)) (index + 1)) lengths 0 = values :=
    consEq triple0 ( consEq triple26 ( consEq triple36 ( consEq triple44 ( consEq triple50 ( consEq triple56 ( consEq triple61 ( consEq triple66 ( consEq triple70 ( consEq triple74 ( consEq triple78 ( consEq triple82 ( consEq triple85 ( consEq triple88 ( consEq triple91 ( consEq triple94 ( consEq triple97 ( consEq triple100 ( consEq triple103 ( consEq triple106 ( consEq triple109 ( consEq triple111 ( consEq triple113 ( consEq triple115 ( consEq triple117 ( consEq triple119 ( consEq triple121 ( consEq triple123 ( consEq triple125 ( consEq triple127 ( consEq triple129 ( consEq triple131 ( consEq triple133 ( consEq triple135 ( consEq triple137 ( consEq triple139 ( consEq triple141 ( consEq triple143 ( consEq triple145 ( consEq triple147 ( consEq triple149 ( consEq triple151 ( consEq triple153 ( consEq triple155 ( consEq triple157 ( consEq triple159 ( consEq triple161 ( consEq triple163 ( consEq triple164 ( consEq triple165 ( consEq triple166 ( consEq triple167 ( consEq triple168 ( consEq triple169 ( consEq triple170 ( consEq triple171 ( consEq triple172 ( consEq triple173 ( consEq triple174 ( consEq triple175 ( consEq triple176 ( consEq triple177 ( consEq triple178 ( consEq triple179 ( consEq triple180 ( consEq triple181 ( consEq triple182 ( consEq triple183 ( consEq triple184 ( consEq triple185 ( consEq triple186 ( consEq triple187 ( consEq triple188 ( consEq triple189 ( consEq triple190 ( consEq triple191 ( consEq triple192 ( consEq triple193 ( consEq triple194 ( consEq triple195 ( consEq triple196 ( consEq triple197 ( consEq triple198 ( consEq triple199 ( consEq triple200 ( consEq triple201 ( consEq triple202 ( consEq triple203 ( consEq triple204 ( consEq triple205 ( consEq triple206 ( consEq triple207 ( consEq triple208 ( consEq triple209 ( consEq triple210 ( consEq triple211 ( consEq triple212 ( consEq triple213 ( consEq triple214 ( consEq triple215 ( consEq triple216 ( consEq triple217 ( consEq triple218 ( consEq triple219 ( consEq triple220 ( consEq triple221 ( consEq triple222 ( consEq triple223 ( consEq triple224 ( consEq triple225 ( consEq triple226 ( consEq triple227 ( consEq triple228 ( consEq triple229 ( consEq triple230 ( consEq triple231 ( consEq triple232 ( consEq triple233 ( consEq triple234 ( consEq triple235 ( consEq triple236 ( consEq triple237 ( consEq triple238 ( consEq triple239 ( consEq triple240 ( consEq triple241 ( consEq triple242 ( consEq triple243 ( consEq triple244 ( consEq triple245 ( consEq triple246 ( consEq triple247 ( consEq triple248 ( consEq triple249 ( consEq triple250 ( consEq triple251 ( consEq triple252 ( consEq triple253 ( consEq triple254 ( consEq triple255 ( consEq triple256 ( consEq triple257 ( consEq triple258 ( consEq triple259 ( consEq triple260 ( consEq triple261 ( consEq triple262 ( consEq triple263 ( consEq triple264 ( consEq triple265 ( consEq triple266 ( consEq triple267 ( consEq triple268 ( consEq triple269 ( consEq triple270 ( consEq triple271 ( consEq triple272 ( consEq triple273 ( consEq triple274 ( consEq triple275 ( consEq triple276 ( consEq triple277 ( consEq triple278 ( consEq triple279 ( consEq triple280 ( consEq triple281 ( consEq triple282 ( consEq triple283 ( consEq triple284 ( consEq triple285 ( consEq triple286 ( consEq triple287 ( consEq triple288 ( consEq triple289 ( consEq triple290 ( consEq triple291 ( consEq triple292 ( consEq triple293 ( consEq triple294 ( consEq triple295 ( consEq triple296 ( consEq triple297 ( consEq triple298 (Eq.refl [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := weightedTripleLower_eq_chunks 1200 300 607 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 607 - 3) (72 * 1200 * 300)) lengths (by decide)
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tailTotal :
    recursiveTailLower (recursiveAlphaBounds 607 1200) 160 = 448539223656 := by
  let lengths : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let values : List Nat := [23165721108, 22558944607, 22000707304, 21441118209, 20808736406, 20235639221, 19647536924, 19121557549, 18456072690, 17917960863, 17303738626, 16787268618, 16188380769, 15586509370, 14903098581, 14213890956, 13596151803, 12973974918, 12346170442, 11711159986, 11068411400, 10418692330, 9762176491, 9097442163, 8425309361, 7745664228, 7057254356, 6524870257, 5820494694, 5109341113, 4388234351, 3824293482, 3086058733, 2340157036, 1668808265, 995317958, 242358488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have blocks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 607 1200) 160) lengths 0 = values :=
    consEq tail0 ( consEq tail2 ( consEq tail4 ( consEq tail6 ( consEq tail8 ( consEq tail10 ( consEq tail12 ( consEq tail14 ( consEq tail16 ( consEq tail18 ( consEq tail20 ( consEq tail22 ( consEq tail24 ( consEq tail26 ( consEq tail28 ( consEq tail30 ( consEq tail32 ( consEq tail34 ( consEq tail36 ( consEq tail38 ( consEq tail40 ( consEq tail42 ( consEq tail44 ( consEq tail46 ( consEq tail48 ( consEq tail50 ( consEq tail52 ( consEq tail54 ( consEq tail56 ( consEq tail58 ( consEq tail60 ( consEq tail62 ( consEq tail64 ( consEq tail66 ( consEq tail68 ( consEq tail70 ( consEq tail72 ( consEq tail74 ( consEq tail76 ( consEq tail78 ( consEq tail80 ( consEq tail82 ( consEq tail84 ( consEq tail86 ( consEq tail88 ( consEq tail90 ( consEq tail92 ( consEq tail94 ( consEq tail96 ( consEq tail98 ( consEq tail100 ( consEq tail102 ( consEq tail104 ( consEq tail106 ( consEq tail108 ( consEq tail110 ( consEq tail112 ( consEq tail114 ( consEq tail116 ( consEq tail118 ( consEq tail120 ( consEq tail122 ( consEq tail124 ( consEq tail126 ( consEq tail128 ( consEq tail130 ( consEq tail132 ( consEq tail134 ( consEq tail136 ( consEq tail138 ( consEq tail140 ( consEq tail142 ( consEq tail144 ( consEq tail146 ( consEq tail148 ( consEq tail150 ( consEq tail152 ( consEq tail154 ( consEq tail156 ( consEq tail158 (Eq.refl []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := recursiveTailLower_eq_chunks (recursiveAlphaBounds 607 1200) 160 lengths (by decide)
  have active : 0 < (recursiveAlphaBounds 607 1200).gammaMin ∧
      (recursiveAlphaBounds 607 1200).tauMax < (recursiveAlphaBounds 607 1200).aMin := by decide
  rw [if_pos active] at part
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem cell :
    recursiveCellData 1200 300 160 607 = ⟨413491030737, 448539223656, 1435257747680⟩ := by
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 607) ∨ 1200 ≤ 607 + 1) := by decide
  have width : 4 * 1200 + 5 * 607 - 3 ≠ 0 := by decide
  dsimp only [recursiveCellData]
  simp only [if_neg active, if_neg width, tripleTotal, tailTotal]
  decide +kernel

private theorem one (j : Nat) :
    recursiveCertificateDataRange 1200 300 160 j 1 =
      (let c := recursiveCellData 1200 300 160 j
       ⟨0 + c.saving, 0 + c.tail, 0 + c.a3, 0 + (if 0 < c.saving then 1 else 0)⟩) := rfl

theorem value :
    recursiveCertificateDataRange 1200 300 160 607 1 = ⟨413491030737, 448539223656, 1435257747680, 1⟩ := by
  rw [one, cell] <;> decide +kernel

end Landau.Cells592to607.C607
