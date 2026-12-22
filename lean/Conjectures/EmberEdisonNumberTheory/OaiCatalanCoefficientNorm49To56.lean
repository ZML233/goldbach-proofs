import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula


open OAI.InternalCatalan

namespace CataBlock

private def gp (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k+1 =>
    let z := gp a b k
    (z.1 * a - z.2 * b, z.1 * b + z.2 * a)

private noncomputable def cm (a b : ℤ) : ℂ := ⟨a,b⟩

private lemma cp (a b : ℤ) (n : ℕ) : cm a b ^ n = cm (gp a b n).1 (gp a b n).2 := by
  induction n with
  | zero => apply Complex.ext <;> simp [cm, gp]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;> simp [cm, gp, Complex.mul_re, Complex.mul_im]

private def term (a b x y : ℤ) (n : ℕ) : ℤ :=
  x * (gp a b n).1 - y * (gp a b n).2

private def scale (n : ℕ) : ℤ := 200000000 * 1000 ^ n

private lemma eval (a b x y : ℤ) (n : ℕ) :
    ((cm x y * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ)) *
      (cm a b * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)) ^ n).re = (term a b x y n : ℝ) / scale n := by
  rw [mul_pow, cp, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    term, cm, scale, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat, inv_pow,
    div_eq_mul_inv, mul_inv_rev]
  ring


private def num (n : ℕ) : ℤ :=
    term 850 0 (-18676904) 0 n +
    term 940 0 (-4283018) 0 n +
    term 0 700 (-66277922) 31907569 n +
    term 0 (-700) (-66277922) (-31907569) n +
    term 0 850 (-1231651) (-6002645) n +
    term 0 (-850) (-1231651) 6002645 n +
    term 92 920 (-3225918) (-8928234) n +
    term 92 (-920) (-3225918) 8928234 n +
    term (-92) 920 (-2105536) 9091287 n +
    term (-92) (-920) (-2105536) (-9091287) n

set_option maxHeartbeats 1700000 in
private lemma expressed (n : ℕ) (hn : n ≠ 0) (hf : barrierFiniteCoeff barrierP2Finite n = 0) :
    barrierP2 n = (num n : ℝ) / scale n := by
  have ht : barrierP2Tail =
    [((cm 850 0 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-18676904) 0 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 940 0 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-4283018) 0 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 0 700 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-66277922) 31907569 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 0 (-700) * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-66277922) (-31907569) * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 0 850 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-1231651) (-6002645) * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 0 (-850) * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-1231651) 6002645 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 92 920 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-3225918) (-8928234) * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm 92 (-920) * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-3225918) 8928234 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm (-92) 920 * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-2105536) 9091287 * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ))),
      ((cm (-92) (-920) * (((1000 : ℝ)⁻¹ : ℝ) : ℂ)), (cm (-2105536) (-9091287) * (((200000000 : ℝ)⁻¹ : ℝ) : ℂ)))] := by
    norm_num [barrierP2Tail, barrierConjugatePair, barrierComplex, cm,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.star_def]
  rw [barrierP2, barrierTrial, if_neg hn, hf, zero_add, ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Complex.add_re, eval, num, Int.cast_add, add_div]
  ring

end CataBlock

open CataBlock
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm49To56 : ((Finset.range 8).sum (fun k =>
      OAI.InternalCatalan.barrierP2 (48 + k + 1) ^ 2 /
        ((48 + k + 1 : ℕ) : ℝ)) ≤ (552 / 1000000000 : ℝ)) := by
  have e49 : num 49 = (-162695399443047382112658403911537605913100390178815842971736934408712273813936613190962122783795911846566339184540891366201804284633274368141386095525888) := by decide +kernel
  have e50 : num 50 = (-831047041673569426085756634128122613707495028636586479395754270865992409870076071927080608394342780478139643050394317698026905174420248393228708323988078592) := by decide +kernel
  have e51 : num 51 = (-226351041455513359966087334279128554073977200423452465818918398563440251937094334273853666569446030737581974779800979726872935075464446023164876694600068104192) := by decide +kernel
  have e52 : num 52 = 286696615478762072199074012497116850718363515688026632807482848701192024852706515358604860803228395071304624627278940095168704843529755505809129150762616568676352 := by decide +kernel
  have e53 : num 53 = (-135656765329614718666692957079031098673136409948142578222360535252796385700854437768707434139927482694601697218217234664616123754373070785006087241192680668558000128) := by decide +kernel
  have e54 : num 54 = (-467692033818686004217397591461737934526513740940801635250442809952385201678502163714481108953522394284525711371639520442401002362767061404260755372853100108537829261312) := by decide +kernel
  have e55 : num 55 = (-165047084668942703241780725888619274896418664118063677118474090570288538888996106137974412521075976643001542770455581923949520629509239319082928156524461925270861645873152) := by decide +kernel
  have e56 : num 56 = 51076331860063204024067454402233000191116254882900600082630272487713576442353364807184088998519150149634174881502925169854006607211867705061235126407477389582734097196777472 := by decide +kernel
  have f49 := expressed 49 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f50 := expressed 50 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f51 := expressed 51 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f52 := expressed 52 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f53 := expressed 53 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f54 := expressed 54 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f55 := expressed 55 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  have f56 := expressed 56 (by decide) (by rw [barrierFiniteCoeff, if_neg (by decide)]; change ((0 : ℤ) : ℝ) / 100000000 = 0; norm_num)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  rw [f49, e49, f50, e50, f51, e51, f52, e52, f53, e53, f54, e54, f55, e55, f56, e56]
  norm_num [scale]


