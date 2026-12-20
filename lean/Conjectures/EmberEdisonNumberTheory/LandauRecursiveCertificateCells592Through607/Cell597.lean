import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part00
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part05
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part06
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part07
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part08
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part09
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part10
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells592Through607.Rows597Part11

namespace Landau.Cells592to607.C597

open Landau

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (ht : xs = ys) :
    a :: xs = b :: ys := by rw [h, ht]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tripleTotal :
    weightedTripleLower 1200 300 597 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 597 - 3) (72 * 1200 * 300)) = 1122357714983 := by
  let lengths : List Nat := [26, 10, 8, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let values : List Nat := [3193586393, 4623360527, 5584947525, 5386369902, 6505933143, 6342580320, 7229938990, 6450916116, 7052437022, 7650379223, 8243387911, 6568159904, 6895558038, 7219870043, 7540865223, 7858350052, 8172138384, 8482077396, 8788017537, 9088517344, 6219897139, 6343566932, 6462907226, 6578019728, 6688883983, 6795521795, 6897982752, 6996275508, 7090343586, 7180303539, 7266059766, 7347578583, 7424925244, 7498062246, 7567197951, 7632490665, 7693840141, 7751153712, 7804491428, 7853929685, 7899477314, 7941206315, 7979140280, 8013328218, 8043799012, 8070680080, 8180242494, 4141263677, 4175083810, 4208668695, 4242045526, 4275177554, 4308108445, 4340804510, 4373295360, 4405538523, 4437579527, 4469385076, 4500987287, 4532345352, 4563500120, 4594416724, 4625132286, 4655605715, 4685873942, 4715906295, 4745734041, 4775325442, 4804706603, 4833851742, 4862789582, 4891493056, 4919987836, 4948247097, 4976299470, 5004116783, 5031726666, 5059099215, 5086265341, 5113211769, 5139968481, 5166500817, 5192850348, 5218976983, 5244913987, 5270624869, 5296149455, 5321453375, 5346562732, 5371467306, 5396199066, 5420730603, 5445084784, 5469227629, 5493198872, 5516968105, 5540568194, 5563951877, 5587178165, 5610212673, 5633090558, 5655776124, 5678295642, 5700622914, 5722791186, 5744771739, 5766590136, 5788227209, 5809719714, 5831035429, 5852203905, 5873190231, 5894027418, 5914688029, 5935200323, 5955545292, 5975751273, 5995788314, 6015689188, 6035421945, 6055017433, 6074444344, 6093736909, 6112872398, 6131882391, 6150735255, 6169459890, 6188024882, 6206460854, 6224741060, 6242903378, 6260917684, 6278809902, 6296552984, 6314178792, 6331656760, 6349017199, 6354643801, 6360498825, 6366519143, 6372747281, 6379157603, 6385783528, 6392607377, 6399665592, 6406931972, 6414396036, 6422005954, 6429796206, 6437750862, 6445906523, 6454237689, 6462775732, 6471480869, 6480344710, 6489339773, 6498503051, 6507807090, 6517288326, 6526926106, 6536742130, 6546681083, 6556775196, 6566998065, 6577382014, 6587902293, 6598596119, 6609410588, 6620362966, 6631426364, 6642637883, 6653969314, 6665457627, 6677059902, 6688779329, 6700587692, 6712522774, 6724565982, 6736754428, 6749049911, 6761464442, 6773971494, 6786606951]
  have blocks : chunkSums (fun index => weightedTripleRowTerm 1200 300 597 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 597 - 3) (72 * 1200 * 300)) (index + 1)) lengths 0 = values :=
    consEq triple0 ( consEq triple26 ( consEq triple36 ( consEq triple44 ( consEq triple50 ( consEq triple56 ( consEq triple61 ( consEq triple66 ( consEq triple70 ( consEq triple74 ( consEq triple78 ( consEq triple82 ( consEq triple85 ( consEq triple88 ( consEq triple91 ( consEq triple94 ( consEq triple97 ( consEq triple100 ( consEq triple103 ( consEq triple106 ( consEq triple109 ( consEq triple111 ( consEq triple113 ( consEq triple115 ( consEq triple117 ( consEq triple119 ( consEq triple121 ( consEq triple123 ( consEq triple125 ( consEq triple127 ( consEq triple129 ( consEq triple131 ( consEq triple133 ( consEq triple135 ( consEq triple137 ( consEq triple139 ( consEq triple141 ( consEq triple143 ( consEq triple145 ( consEq triple147 ( consEq triple149 ( consEq triple151 ( consEq triple153 ( consEq triple155 ( consEq triple157 ( consEq triple159 ( consEq triple161 ( consEq triple163 ( consEq triple164 ( consEq triple165 ( consEq triple166 ( consEq triple167 ( consEq triple168 ( consEq triple169 ( consEq triple170 ( consEq triple171 ( consEq triple172 ( consEq triple173 ( consEq triple174 ( consEq triple175 ( consEq triple176 ( consEq triple177 ( consEq triple178 ( consEq triple179 ( consEq triple180 ( consEq triple181 ( consEq triple182 ( consEq triple183 ( consEq triple184 ( consEq triple185 ( consEq triple186 ( consEq triple187 ( consEq triple188 ( consEq triple189 ( consEq triple190 ( consEq triple191 ( consEq triple192 ( consEq triple193 ( consEq triple194 ( consEq triple195 ( consEq triple196 ( consEq triple197 ( consEq triple198 ( consEq triple199 ( consEq triple200 ( consEq triple201 ( consEq triple202 ( consEq triple203 ( consEq triple204 ( consEq triple205 ( consEq triple206 ( consEq triple207 ( consEq triple208 ( consEq triple209 ( consEq triple210 ( consEq triple211 ( consEq triple212 ( consEq triple213 ( consEq triple214 ( consEq triple215 ( consEq triple216 ( consEq triple217 ( consEq triple218 ( consEq triple219 ( consEq triple220 ( consEq triple221 ( consEq triple222 ( consEq triple223 ( consEq triple224 ( consEq triple225 ( consEq triple226 ( consEq triple227 ( consEq triple228 ( consEq triple229 ( consEq triple230 ( consEq triple231 ( consEq triple232 ( consEq triple233 ( consEq triple234 ( consEq triple235 ( consEq triple236 ( consEq triple237 ( consEq triple238 ( consEq triple239 ( consEq triple240 ( consEq triple241 ( consEq triple242 ( consEq triple243 ( consEq triple244 ( consEq triple245 ( consEq triple246 ( consEq triple247 ( consEq triple248 ( consEq triple249 ( consEq triple250 ( consEq triple251 ( consEq triple252 ( consEq triple253 ( consEq triple254 ( consEq triple255 ( consEq triple256 ( consEq triple257 ( consEq triple258 ( consEq triple259 ( consEq triple260 ( consEq triple261 ( consEq triple262 ( consEq triple263 ( consEq triple264 ( consEq triple265 ( consEq triple266 ( consEq triple267 ( consEq triple268 ( consEq triple269 ( consEq triple270 ( consEq triple271 ( consEq triple272 ( consEq triple273 ( consEq triple274 ( consEq triple275 ( consEq triple276 ( consEq triple277 ( consEq triple278 ( consEq triple279 ( consEq triple280 ( consEq triple281 ( consEq triple282 ( consEq triple283 ( consEq triple284 ( consEq triple285 ( consEq triple286 ( consEq triple287 ( consEq triple288 ( consEq triple289 ( consEq triple290 ( consEq triple291 ( consEq triple292 ( consEq triple293 ( consEq triple294 ( consEq triple295 ( consEq triple296 ( consEq triple297 ( consEq triple298 (Eq.refl [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := weightedTripleLower_eq_chunks 1200 300 597 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 597 - 3) (72 * 1200 * 300)) lengths (by decide)
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem tailTotal :
    recursiveTailLower (recursiveAlphaBounds 597 1200) 160 = 446833001181 := by
  let lengths : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let values : List Nat := [22824909204, 22224972810, 21687832642, 21138702760, 20523134657, 20024139699, 19388780721, 18877443563, 18349385001, 17781455972, 17209820872, 16563128930, 15910929197, 15325943823, 14736931597, 14143729707, 13546174468, 12790255223, 12182257970, 11567244386, 10945462969, 10317385236, 9681337487, 9196234829, 8546447411, 7888903810, 7224616149, 6551699345, 5871961258, 5343631630, 4648053267, 3943362426, 3311959795, 2672000189, 1942147529, 1286499648, 627344984, 36780017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have blocks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 597 1200) 160) lengths 0 = values :=
    consEq tail0 ( consEq tail2 ( consEq tail4 ( consEq tail6 ( consEq tail8 ( consEq tail10 ( consEq tail12 ( consEq tail14 ( consEq tail16 ( consEq tail18 ( consEq tail20 ( consEq tail22 ( consEq tail24 ( consEq tail26 ( consEq tail28 ( consEq tail30 ( consEq tail32 ( consEq tail34 ( consEq tail36 ( consEq tail38 ( consEq tail40 ( consEq tail42 ( consEq tail44 ( consEq tail46 ( consEq tail48 ( consEq tail50 ( consEq tail52 ( consEq tail54 ( consEq tail56 ( consEq tail58 ( consEq tail60 ( consEq tail62 ( consEq tail64 ( consEq tail66 ( consEq tail68 ( consEq tail70 ( consEq tail72 ( consEq tail74 ( consEq tail76 ( consEq tail78 ( consEq tail80 ( consEq tail82 ( consEq tail84 ( consEq tail86 ( consEq tail88 ( consEq tail90 ( consEq tail92 ( consEq tail94 ( consEq tail96 ( consEq tail98 ( consEq tail100 ( consEq tail102 ( consEq tail104 ( consEq tail106 ( consEq tail108 ( consEq tail110 ( consEq tail112 ( consEq tail114 ( consEq tail116 ( consEq tail118 ( consEq tail120 ( consEq tail122 ( consEq tail124 ( consEq tail126 ( consEq tail128 ( consEq tail130 ( consEq tail132 ( consEq tail134 ( consEq tail136 ( consEq tail138 ( consEq tail140 ( consEq tail142 ( consEq tail144 ( consEq tail146 ( consEq tail148 ( consEq tail150 ( consEq tail152 ( consEq tail154 ( consEq tail156 ( consEq tail158 (Eq.refl []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have part := recursiveTailLower_eq_chunks (recursiveAlphaBounds 597 1200) 160 lengths (by decide)
  have active : 0 < (recursiveAlphaBounds 597 1200).gammaMin ∧
      (recursiveAlphaBounds 597 1200).tauMax < (recursiveAlphaBounds 597 1200).aMin := by decide
  rw [if_pos active] at part
  exact part.trans ((congrArg List.sum blocks).trans (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem cell :
    recursiveCellData 1200 300 160 597 = ⟨435571853450, 446833001181, 1355948414413⟩ := by
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 597) ∨ 1200 ≤ 597 + 1) := by decide
  have width : 4 * 1200 + 5 * 597 - 3 ≠ 0 := by decide
  dsimp only [recursiveCellData]
  simp only [if_neg active, if_neg width, tripleTotal, tailTotal]
  decide +kernel

private theorem one (j : Nat) :
    recursiveCertificateDataRange 1200 300 160 j 1 =
      (let c := recursiveCellData 1200 300 160 j
       ⟨0 + c.saving, 0 + c.tail, 0 + c.a3, 0 + (if 0 < c.saving then 1 else 0)⟩) := rfl

theorem value :
    recursiveCertificateDataRange 1200 300 160 597 1 = ⟨435571853450, 446833001181, 1355948414413, 1⟩ := by
  rw [one, cell] <;> decide +kernel

end Landau.Cells592to607.C597
