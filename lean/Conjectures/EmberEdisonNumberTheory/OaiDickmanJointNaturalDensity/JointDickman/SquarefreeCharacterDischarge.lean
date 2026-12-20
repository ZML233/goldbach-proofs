import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CharacterScaleDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterPerron
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronLeftDecay
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ResidueCalcOnRectangles_ec4f493893aa
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterRieszKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set MeasureTheory

noncomputable def characterNormalizedPerron {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z L : ℝ) (w : ℂ) : ℂ :=
  LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) (1+w) *
    exp ((L:ℂ)*w) / ((1+w)*(2+w))

noncomputable def characterRieszKernel {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  characterContourSeries χ z f (1+w) * exp ((L:ℂ)*w) / ((1+w)*(2+w))

theorem characterRieszKernel_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    ‖characterRieszKernel χ z L f w‖ =
      ‖characterContourSeries χ z f (1+w)‖ * Real.exp (L*w.re) / (‖1+w‖*‖2+w‖) := by
  simp only [characterRieszKernel, norm_div, norm_mul, Complex.norm_exp,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

theorem characterNormalizedPerron_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z L : ℝ) (w : ℂ) :
    (Real.exp L:ℂ)*characterNormalizedPerron χ z L w =
      LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) (1+w) *
        Perron.f (Real.exp L) (1+w) := by
  have he : ((Real.exp L:ℝ):ℂ)^(1+w) = (Real.exp L:ℂ)*exp ((L:ℂ)*w) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
      ←Complex.ofReal_log (Real.exp_pos L).le, Real.log_exp, mul_add, mul_one,
      Complex.exp_add, ←Complex.ofReal_exp]
  rw [characterNormalizedPerron, Perron.f, he]
  rw [show (1:ℂ)+w+1 = 2+w by ring]
  ring

theorem characterNormalizedPerron_riesz {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 < c) :
    (Real.exp L:ℂ)*VerticalIntegral' (characterNormalizedPerron χ z L) c =
      squarefreeCharacterRieszSum χ z (Real.exp L) := by
  have hp := squarefreeCharacter_perron_riesz χ hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith)
  rw [←hp]
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  have heq : (fun t : ℝ => (Real.exp L:ℂ)*
      characterNormalizedPerron χ z L ((c:ℂ)+(t:ℂ)*I)) =
    (fun t : ℝ => LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q))
      (((1+c:ℝ):ℂ)+(t:ℂ)*I) * Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)) := by
    funext t
    rw [characterNormalizedPerron_eq]
    congr 2 <;> push_cast <;> ring
  rw [←heq, integral_const_mul]
  ring

theorem characterRieszKernel_point_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L B : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hB : 0 ≤ B) (hs : 1/2 ≤ (1+w).re)
    (hb : ‖characterContourSeries χ z f (1+w)‖ ≤ B) :
    ‖characterRieszKernel χ z L f w‖ ≤ 5*B*Real.exp (L*w.re)/(1+w.im^2) := by
  have hd : 1/(‖1+w‖*‖2+w‖) ≤ 5/(1+w.im^2) := by
    simpa only [add_im, one_im, zero_add, show (1:ℂ)+w+1 = 2+w by ring] using
      rieszDenominator_inv_bound hs
  rw [characterRieszKernel_norm]
  calc
    _ = (‖characterContourSeries χ z f (1+w)‖*Real.exp (L*w.re)) *
        (1/(‖1+w‖*‖2+w‖)) := by ring
    _ ≤ (B*Real.exp (L*w.re))*(5/(1+w.im^2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hd
        (by positivity) (by positivity)
    _ = _ := by ring

theorem characterRieszKernel_left_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L δ T B : ℝ} {f : ℂ → ℂ}
    (hδ : δ ≤ 1/2) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (-T) T,
      ‖characterContourSeries χ z f (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))‖ ≤ B) :
    ‖VIntegral (characterRieszKernel χ z L f) (-δ) (-T) T‖ ≤
      (5*B*Real.exp (-(L*δ)))*Real.pi := by
  apply verticalIntegral_bound_by_cauchy hT (by positivity)
  intro t ht
  have hs : 1/2 ≤ (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I)).re := by simp; linarith
  have he := characterRieszKernel_point_bound χ (L := L) hB hs (hb t ⟨ht.1.le,ht.2⟩)
  simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, mul_neg] using he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex

theorem characterLSeries_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) s‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*|s.im|^(1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := characterContourSeries_small_power hz hz1
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 1/4)
  refine ⟨C*3^(1/4:ℝ), by positivity, ?_⟩
  intro q _ χ hn s hs hs2 ht
  have ht0 : 0 < |s.im| := by linarith
  have hnS : ‖s‖+2 ≤ 3*|s.im| := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
    linarith
  have hbase : ((q:ℝ)+2)*(‖s‖+2) ≤ 3*(((q:ℝ)+2)*|s.im|) := by
    nlinarith [mul_le_mul_of_nonneg_left hnS (show (0:ℝ) ≤ q+2 by positivity)]
  have hp : |s.im|^(1/4:ℝ) ≤ |s.im|^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h := hb q χ hn (primeCharacterLog χ) s (by linarith) (primeCharacterLog_exp χ hs)
  rw [characterContourSeries, ←squarefreeCharacterDirichletSeries_factorization χ hz hz1 hs] at h
  calc
    _ ≤ C*(((q:ℝ)+2)*(‖s‖+2))^(1/4:ℝ) := h
    _ ≤ C*(3*(((q:ℝ)+2)*|s.im|))^(1/4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num)) hC.le
    _ = C*3^(1/4:ℝ)*((q:ℝ)+2)^(1/4:ℝ)*|s.im|^(1/4:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) ht0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem characterNormalizedPerron_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z L : ℝ) (w : ℂ) :
    ‖characterNormalizedPerron χ z L w‖ =
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) (1+w)‖ *
        Real.exp (L*w.re) / (‖1+w‖*‖2+w‖) := by
  simp only [characterNormalizedPerron, norm_div, norm_mul, Complex.norm_exp,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

theorem characterNormalizedPerron_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (L : ℝ) (w : ℂ), 0 < w.re → w.re ≤ 1 → 3 < |w.im| →
      ‖characterNormalizedPerron χ z L w‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := characterLSeries_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L w hw hw1 ht
  have ht0 : 0 < |w.im| := by linarith
  have hs := hb q χ hn (1+w) (by simpa using hw)
    (by simp only [add_re, one_re]; linarith) (by simpa using ht)
  simp only [add_im, one_im, zero_add] at hs
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖ := by
    simpa only [add_im, one_im, zero_add, sq_abs,
      show (1:ℂ)+w+1 = 2+w by ring] using rieszDenominator_im_lower_bound (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ) := by
    rw [←Real.rpow_ofNat, ←Real.rpow_sub ht0]
    norm_num
  rw [characterNormalizedPerron_norm]
  calc
    _ ≤ (C*((q:ℝ)+2)^(1/4:ℝ)*|w.im|^(1/2:ℝ)*Real.exp (L*w.re))/|w.im|^2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
        (pow_pos ht0 2) hd
    _ = C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*w.re)*
        (|w.im|^(1/2:ℝ)/|w.im|^2) := by ring
    _ = _ := by rw [hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronIntegrable.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory

 theorem squarefreeCharacterWeight_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    ‖(squarefreeWeight z n:ℂ)*χ (n:ZMod q)‖ ≤ 1 := by
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
  simpa only [Complex.norm_real, Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n

theorem characterLSeries_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℝ) :
    Measurable (LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q))) := by
  apply Measurable.tsum
  intro n
  apply Continuous.measurable
  exact continuous_iff_continuousAt.mpr (fun s => (LSeries.hasDerivAt_term _ n s).continuousAt)

theorem characterLSeries_vertical_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) ((σ:ℂ)+(t:ℂ)*I)‖ ≤ M := by
  have hs (t : ℝ) : LSeriesSummable
      (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) ((σ:ℂ)+(t:ℂ)*I) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => squarefreeCharacterWeight_norm_le_one χ hz hz1 n) (by simpa using hσ)
  let M := ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q))
    ((σ:ℂ)+(0:ℂ)*I) n‖
  refine ⟨M,tsum_nonneg (fun _ => norm_nonneg _),fun t => ?_⟩
  calc
    _ ≤ ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q))
        ((σ:ℂ)+(t:ℂ)*I) n‖ := norm_tsum_le_tsum_norm (hs t).norm
    _ = M := by
      apply tsum_congr
      intro n
      simp only [LSeries.norm_term_eq, add_re, ofReal_re, mul_re, ofReal_im,
        I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem characterNormalizedPerron_integrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 < c) :
    Integrable (fun t : ℝ => characterNormalizedPerron χ z L ((c:ℂ)+(t:ℂ)*I)) := by
  obtain ⟨M,hM,hMb⟩ := characterLSeries_vertical_bound χ hz hz1 (show 1 < 1+c by linarith)
  have hm : Measurable (fun t : ℝ => characterNormalizedPerron χ z L ((c:ℂ)+(t:ℂ)*I)) := by
    unfold characterNormalizedPerron
    exact ((characterLSeries_measurable χ z).comp (by fun_prop)).mul (by fun_prop) |>.div (by fun_prop)
  have hi : Integrable (fun t : ℝ => (5*M*Real.exp (L*c))/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*M*Real.exp (L*c))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [characterNormalizedPerron_norm]
  have hseries : ‖LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q))
      (1+((c:ℂ)+(t:ℂ)*I))‖ ≤ M := by
    convert hMb t using 1
    congr 2
    push_cast
    ring
  have hden := rieszDenominator_inv_bound (s := 1+((c:ℂ)+(t:ℂ)*I)) (by simp; linarith)
  have hden' : 1/(‖1+((c:ℂ)+(t:ℂ)*I)‖*‖2+((c:ℂ)+(t:ℂ)*I)‖) ≤ 5/(1+t^2) := by
    simpa only [show (1:ℂ)+((c:ℂ)+(t:ℂ)*I)+1 = 2+((c:ℂ)+(t:ℂ)*I) by ring,
      (add_im), one_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      zero_add, add_zero] using hden
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
  calc
    _ ≤ (M*Real.exp (L*c))*(5/(1+t^2)) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul (mul_le_mul_of_nonneg_right hseries (Real.exp_pos _).le)
        _ (by positivity) (by positivity)
      simpa only [one_div] using hden'
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterRieszDifference.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset

noncomputable def squarefreeCharacterPrimitive {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z x : ℝ) : ℂ := (x:ℂ)*squarefreeCharacterRieszSum χ z x

theorem squarefreeCharacterPrimitive_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) {x : ℝ} (hx : 0 < x) :
    squarefreeCharacterPrimitive χ z x =
      ∑ n ∈ range (⌊x⌋₊+1), (squarefreeWeight z n:ℂ)*χ (n:ZMod q)*(max (x-(n:ℝ)) 0:ℝ) := by
  rw [squarefreeCharacterPrimitive, squarefreeCharacterRieszSum, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (by
    simpa only [mem_range, Nat.lt_succ_iff] using hn)
  rw [max_eq_left (sub_nonneg.mpr hnle)]
  push_cast
  field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne']

theorem squarefreeCharacterPrimitive_eq_sum_to {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) {x : ℝ} {N : ℕ} (hx : 0 < x) (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeCharacterPrimitive χ z x =
      ∑ n ∈ range N, (squarefreeWeight z n:ℂ)*χ (n:ZMod q)*(max (x-(n:ℝ)) 0:ℝ) := by
  rw [squarefreeCharacterPrimitive_eq_sum χ z hx]
  apply sum_subset (range_mono hN)
  intro n _ hn
  have hnot : ¬(n:ℝ) ≤ x := by
    intro h
    apply hn
    simpa only [mem_range, Nat.lt_succ_iff] using (Nat.le_floor_iff hx.le).mpr h
  rw [max_eq_right (by linarith : x-(n:ℝ) ≤ 0)]
  simp

theorem squarefreeCharacterSum_eq_sum_range {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z x : ℝ) :
    squarefreeCharacterSum χ z x = ∑ n ∈ range (⌊x⌋₊+1),
      (squarefreeWeight z n:ℂ)*χ (n:ZMod q) := by
  rw [Nat.range_succ_eq_Icc_zero, ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊)]
  simp [squarefreeCharacterSum]

theorem squarefreeCharacterSum_eq_sum_to {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeCharacterSum χ z x =
      ∑ n ∈ range N, if (n:ℝ) ≤ x then (squarefreeWeight z n:ℂ)*χ (n:ZMod q) else 0 := by
  rw [squarefreeCharacterSum_eq_sum_range]
  calc
    _ = ∑ n ∈ range (⌊x⌋₊+1), if (n:ℝ) ≤ x then
        (squarefreeWeight z n:ℂ)*χ (n:ZMod q) else 0 := by
      apply sum_congr rfl
      intro n hn
      exact (ite_eq_left ((Nat.le_floor_iff hx).mp (by
        simpa only [mem_range, Nat.lt_succ_iff] using hn))).symm
    _ = _ := by
      apply sum_subset (range_mono hN)
      intro n _ hn
      apply ite_eq_right
      intro h
      apply hn
      simpa only [mem_range, Nat.lt_succ_iff] using (Nat.le_floor_iff hx).mpr h

theorem squarefreeCharacterPrimitive_difference {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z x y : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    ‖squarefreeCharacterPrimitive χ z y-squarefreeCharacterPrimitive χ z x-
      ((y-x):ℂ)*squarefreeCharacterSum χ z x‖ ≤ (y-x)*(y-x+1) := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : ⌊x⌋₊+1 ≤ ⌊y⌋₊+1 := Nat.add_le_add_right (Nat.floor_mono hxy) _
  rw [squarefreeCharacterPrimitive_eq_sum_to χ z hy le_rfl,
    squarefreeCharacterPrimitive_eq_sum_to χ z hx hN,
    squarefreeCharacterSum_eq_sum_to χ z hx.le hN]
  have hb := finite_complex_riesz_difference_bound (range (⌊y⌋₊+1))
    (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) (fun n => (n:ℝ))
    (fun n _ => squarefreeCharacterWeight_norm_le_one χ hz hz1 n) hxy
  have he : (range (⌊y⌋₊+1)).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ y) = Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc,
      Nat.le_floor_iff hy.le, Nat.floor_lt hx.le]
    tauto
  rw [he, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hxy)] at hb
  have hcount : (⌊y⌋₊:ℝ)-(⌊x⌋₊:ℝ) ≤ y-x+1 := by
    have hl := Nat.floor_le hy.le
    have hu := Nat.lt_floor_add_one x
    linarith
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_right hcount (sub_nonneg.mpr hxy)])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronTails.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem characterNormalizedPerron_tail_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L c T ε : ℝ, 0 < c → c ≤ 1 → 3 < T → |ε| = 1 →
      ‖∫ t : ℝ in Ioi T, characterNormalizedPerron χ z L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)‖ ≤
        2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := characterNormalizedPerron_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L c T ε hc hc1 hT hε
  have hT0 : 0 < T := by linarith
  have hi : IntegrableOn (fun t : ℝ =>
      C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*t^(-3/2:ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0).const_mul _
  calc
    _ ≤ ∫ t : ℝ in Ioi T, C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*t^(-3/2:ℝ) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      have hp := hb q χ hn L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)
        (by simpa using hc) (by simpa using hc1)
        (by simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
          mul_zero, zero_add, add_zero, abs_mul, hε, one_mul, abs_of_pos ht0] using hT.trans ht)
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add,
        abs_mul, hε, one_mul, abs_of_pos ht0] using hp
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0]
      norm_num
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronTruncation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem characterNormalizedPerron_truncation_bound {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L c T : ℝ, 0 < c → c ≤ 1 → 3 < T →
      ‖VerticalIntegral' (characterNormalizedPerron χ z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (characterNormalizedPerron χ z L) c (-T) T‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := characterNormalizedPerron_tail_bound hz hz1
  refine ⟨4*C/(2*Real.pi), by positivity, ?_⟩
  intro q _ χ hn L c T hc hc1 hT
  let P := characterNormalizedPerron χ z L
  have hlo : ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [←integral_comp_neg_Ioi T (fun t : ℝ => P ((c:ℂ)+(t:ℂ)*I))]
    simpa only [neg_one_mul] using hb q χ hn L c T (-1) hc hc1 hT (by norm_num)
  have hhi : ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [one_mul] using hb q χ hn L c T 1 hc hc1 hT (by norm_num)
  have heq : VerticalIntegral' P c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral P c (-T) T =
      (1/(2*(Real.pi:ℂ)*I))*I*
        ((∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)) +
         (∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I))) := by
    rw [VerticalIntegral', verticalIntegral_split_three (-T) T
      (characterNormalizedPerron_integrable χ hz hz1 hc)]
    simp only [smul_eq_mul]
    ring
  rw [heq, norm_mul, norm_mul, perron_normalization_norm, norm_I, mul_one]
  calc
    _ ≤ (1/(2*Real.pi))*(
      ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ +
      ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1/(2*Real.pi))*(2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterContourEdges.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem characterRieszKernel_horizontal_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L δ c T B ε : ℝ} {f : ℂ → ℂ}
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1/2) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hε : |ε| = 1)
    (hb : ∀ u ∈ Icc (-δ) c,
      ‖characterContourSeries χ z f (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))‖ ≤ B) :
    ‖HIntegral (characterRieszKernel χ z L f) (-δ) c (ε*T)‖ ≤
      (5*B*Real.exp (L*c)/(1+T^2))*(δ+c) := by
  have hac : -δ ≤ c := by linarith
  unfold HIntegral
  have hbound : ‖∫ u in -δ..c,
      characterRieszKernel χ z L f ((u:ℂ)+((ε*T:ℝ):ℂ)*I)‖ ≤
      (5*B*Real.exp (L*c)/(1+T^2))*|c-(-δ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' : -δ ≤ u ∧ u ≤ c := by
      have hh : u ∈ Ioc (-δ) c := by simpa only [uIoc_of_le hac] using hu
      exact ⟨hh.1.le,hh.2⟩
    have hre : (((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re = u := by simp
    have him : (((u:ℂ)+((ε*T:ℝ):ℂ)*I)).im^2 = T^2 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
        mul_zero, zero_add, add_zero]
      have heps : ε^2 = 1 := by nlinarith [sq_abs ε]
      rw [mul_pow, heps, one_mul]
    have hs : 1/2 ≤ (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re := by
      simp only [add_re, one_re, hre]
      linarith [hu'.1]
    have hp := characterRieszKernel_point_bound χ (L := L) hB hs (hb u hu')
    rw [hre, him] at hp
    apply hp.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hL)) (by positivity)
  rw [abs_of_nonneg (by linarith : 0 ≤ c-(-δ))] at hbound
  simpa only [sub_neg_eq_add, add_comm c δ] using hbound

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterContourShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set MeasureTheory

theorem characterRieszKernel_finite_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z L δ c T : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1/4) (hc : 0 < c) (hc1 : c ≤ 1/2) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T))) :
    VIntegral (characterRieszKernel χ z L f) c (-T) T =
      VIntegral (characterRieszKernel χ z L f) (-δ/2) (-T) T +
      HIntegral (characterRieszKernel χ z L f) (-δ/2) c T -
      HIntegral (characterRieszKernel χ z L f) (-δ/2) c (-T) := by
  have has := characterContourSeries_analyticOnNhd χ hz hz1 hδ4 hf
  have hhol : DifferentiableOn ℂ (characterRieszKernel χ z L f)
      (Rectangle (-((δ/2:ℝ):ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)) := by
    intro w hw
    have hrect := (mem_Rect (by simpa using (show -(δ/2) ≤ c by linarith))
      (by simpa using (show -T ≤ T by linarith)) w).mp hw
    have hre : -(δ/2) ≤ w.re ∧ w.re ≤ c := by simpa using And.intro hrect.1 hrect.2.1
    have him : -T ≤ w.im ∧ w.im ≤ T := by simpa using hrect.2.2
    have hmem : 1+w ∈ zetaOpenRectangle δ (2*T) := by
      change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧
        (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
      simp only [add_re, one_re, add_im, one_im, zero_add]
      constructor <;> constructor <;> linarith [hre.1,hre.2,him.1,him.2]
    have hne1 : (1:ℂ)+w ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at hh
      linarith [hre.1]
    have hne2 : (2:ℂ)+w ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      norm_num at hh
      linarith [hre.1]
    have ha : AnalyticAt ℂ (fun v => characterContourSeries χ z f (1+v)) w :=
      (has (1+w) hmem).comp (analyticAt_const.add analyticAt_id)
    exact ((ha.mul ((analyticAt_const.mul analyticAt_id).cexp)).div
      ((analyticAt_const.add analyticAt_id).mul (analyticAt_const.add analyticAt_id))
      (mul_ne_zero hne1 hne2)).differentiableAt.differentiableWithinAt
  have he := HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) hhol subset_rfl
  simp only [RectangleIntegral, add_re, sub_re, neg_re, ofReal_re, ofReal_im,
    I_re, I_im, mul_re, mul_im, neg_zero, mul_zero, mul_one, zero_add,
    (add_zero), sub_zero, zero_sub, add_im, sub_im, neg_im] at he
  simp only [neg_div] at he ⊢
  linear_combination he

theorem characterNormalizedPerron_finite_shift {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z L δ c T : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1/4) (hc : 0 < c) (hc1 : c ≤ 1/2) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)))
    (hf0 : f (3/2) = primeCharacterLog χ (3/2))
    (he : ∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = χ.LFunction s) :
    VIntegral (characterNormalizedPerron χ z L) c (-T) T =
      VIntegral (characterRieszKernel χ z L f) (-δ/2) (-T) T +
      HIntegral (characterRieszKernel χ z L f) (-δ/2) c T -
      HIntegral (characterRieszKernel χ z L f) (-δ/2) c (-T) := by
  rw [←characterRieszKernel_finite_shift χ hz hz1 hδ hδ4 hc hc1 hT hf]
  unfold VIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have htt : -T ≤ t ∧ t ≤ T := by
    simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_Icc] using ht
  have hmem : 1+((c:ℂ)+(t:ℂ)*I) ∈ zetaOpenRectangle 0 (2*T) := by
    change (1-0 < (1+((c:ℂ)+(t:ℂ)*I)).re ∧ (1+((c:ℂ)+(t:ℂ)*I)).re < 2) ∧
      (-(2*T) < (1+((c:ℂ)+(t:ℂ)*I)).im ∧ (1+((c:ℂ)+(t:ℂ)*I)).im < 2*T)
    simp only [sub_zero, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
      mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    constructor <;> constructor <;> linarith [htt.1,htt.2]
  unfold characterNormalizedPerron characterRieszKernel
  dsimp only
  rw [characterContourSeries_eq_LSeries χ hz hz1 hδ (by linarith) hf hf0 he hmem]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterContourEstimate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem characterPerron_contour_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L δ c T B : ℝ, 0 ≤ L → 0 < δ → δ ≤ 1/4 → 0 < c → c ≤ 1/2 → 3 < T → 0 ≤ B →
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)) →
      f (3/2) = primeCharacterLog χ (3/2) →
      (∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = χ.LFunction s) →
      (∀ t ∈ Icc (-T) T,
        ‖characterContourSeries χ z f (1+(((-δ/2:ℝ):ℂ)+(t:ℂ)*I))‖ ≤ B) →
      (∀ u ∈ Icc (-δ/2) c,
        ‖characterContourSeries χ z f (1+((u:ℂ)+(T:ℂ)*I))‖ ≤ B) →
      (∀ u ∈ Icc (-δ/2) c,
        ‖characterContourSeries χ z f (1+((u:ℂ)-(T:ℂ)*I))‖ ≤ B) →
      ‖VerticalIntegral' (characterNormalizedPerron χ z L) c‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
          2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))) := by
  obtain ⟨C,hC,htr⟩ := characterNormalizedPerron_truncation_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L δ c T B hL hδ hδ4 hc hc1 hT hB f hf hf0 he hl hu hd
  have hleft := characterRieszKernel_left_bound χ (z := z) (f := f) (L := L) (δ := δ/2) (T := T) (B := B)
    (by linarith) (by linarith) hB (by simpa only [neg_div] using hl)
  have hup := characterRieszKernel_horizontal_bound χ (z := z) (f := f) (L := L) (δ := δ/2) (T := T) (B := B)
    (ε := 1) (by linarith) (by linarith) hc.le hL hB (by norm_num)
    (by simpa only [one_mul, neg_div] using hu)
  have hdown := characterRieszKernel_horizontal_bound χ (z := z) (f := f) (L := L) (δ := δ/2) (T := T) (B := B)
    (ε := -1) (by linarith) (by linarith) hc.le hL hB (by norm_num)
    (by simpa only [neg_one_mul, one_mul, ofReal_neg, neg_mul, ←sub_eq_add_neg, neg_div] using hd)
  have hs := characterNormalizedPerron_finite_shift χ (L := L) hz hz1 hδ hδ4 hc hc1 (by linarith) hf hf0 he
  have hnorm : ‖(1/(2*(Real.pi:ℂ)*I))*VIntegral (characterNormalizedPerron χ z L) c (-T) T‖ ≤
      (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
        2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))) := by
    rw [hs, norm_mul, perron_normalization_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := (norm_sub_le
      (VIntegral (characterRieszKernel χ z L f) (-δ/2) (-T) T +
        HIntegral (characterRieszKernel χ z L f) (-δ/2) c T)
      (HIntegral (characterRieszKernel χ z L f) (-δ/2) c (-T))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    have hp : ‖HIntegral (characterRieszKernel χ z L f) (-δ/2) c T‖ ≤
        (5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c) := by simpa only [one_mul, neg_div] using hup
    have hm : ‖HIntegral (characterRieszKernel χ z L f) (-δ/2) c (-T)‖ ≤
        (5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c) := by simpa only [neg_one_mul, neg_div] using hdown
    have hj : ‖VIntegral (characterRieszKernel χ z L f) (-δ/2) (-T) T‖ ≤
        (5*B*Real.exp (-(L*(δ/2))))*Real.pi := by simpa only [neg_div] using hleft
    linarith
  have htriangle := norm_add_le
    (VerticalIntegral' (characterNormalizedPerron χ z L) c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral (characterNormalizedPerron χ z L) c (-T) T)
    ((1/(2*(Real.pi:ℂ)*I))*VIntegral (characterNormalizedPerron χ z L) c (-T) T)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans (add_le_add (htr q χ hn L c T hc (by linarith) hT) hnorm)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronEstimate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem characterPerron_estimate {z ε : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ A C K : ℝ, 0 < A ∧ A ≤ 1/4 ∧ 0 < C ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L c T : ℝ, 0 ≤ L → 0 < c → c ≤ 1/2 → 3 < T →
      let δ := characterContourWidth A ε q (2*T)
      let B := K*(((q:ℝ)+2)*(T+2))^(1/4:ℝ)
      ‖VerticalIntegral' (characterNormalizedPerron χ z L) c‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
          2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))) := by
  obtain ⟨A,hA,hA4,hlog⟩ := character_rectangle_log hε hε1
  obtain ⟨C,hC,hest⟩ := characterPerron_contour_bound hz hz1
  obtain ⟨K,hK,hbounds⟩ := characterContourSeries_closed_rectangle_bound hz hz1
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 1/4)
  refine ⟨A,C,K,hA,hA4,hC,hK,?_⟩
  intro q _ χ hn L c T hL hc hc1 hT
  let δ := characterContourWidth A ε q (2*T)
  let B := K*(((q:ℝ)+2)*(T+2))^(1/4:ℝ)
  have hδ : 0 < δ := by
    dsimp [δ, characterContourWidth]
    exact mul_pos hA (Real.rpow_pos_of_pos (by positivity) _)
  have hδ4 : δ ≤ 1/4 := by
    have hw : 1 ≤ ((q:ℝ)+2)*(2*T+2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hw (show -ε ≤ 0 by linarith)
    exact (mul_le_of_le_one_right hA.le hp).trans hA4
  obtain ⟨f,hf,hf0,he⟩ := hlog q χ hn (2*T) (by linarith)
    (primeCharacterLog χ (3/2)) (primeCharacterLog_exp χ (by norm_num))
  have hb (w : ℂ) (hw : -δ/2 ≤ w.re) (hwc : w.re ≤ c) (hwi : |w.im| ≤ T) :
      ‖characterContourSeries χ z f (1+w)‖ ≤ B :=
    hbounds q χ hn δ c T hδ hδ4 hc1 (by linarith) f he w hw hwc hwi
  apply hest q χ hn L δ c T B hL hδ hδ4 hc hc1 hT (by dsimp [B]; positivity) f hf hf0 he
  · intro t ht
    apply hb
    · simp
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, sub_zero, add_zero]
      linarith
    · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
        mul_one, zero_add, add_zero] using abs_le.mpr ht
  · intro u hu
    apply hb
    · simpa using hu.1
    · simpa using hu.2
    · simp [abs_of_pos (show 0 < T by linarith)]
  · intro u hu
    have hw : |((u:ℂ)-(T:ℂ)*I).im| ≤ T := by
      simp [abs_of_pos (show 0 < T by linarith)]
    have hh := hb ((u:ℂ)-(T:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2) hw
    simpa only [sub_eq_add_neg] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterPerronLogBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem characterPerron_log_bound {z C D : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q:ℝ) ≤ L^C → χ ≠ 1 →
        ‖VerticalIntegral' (characterNormalizedPerron χ z L) (1/L)‖ ≤ K*L^(-D) := by
  obtain ⟨B,ε,hB,hε,hε1,hprod,hBt,hBh⟩ := character_scale_choose hC hD
  obtain ⟨A,F,G,hA,hA4,hF,hG,hest⟩ := characterPerron_estimate hz hz1 hε hε1
  let K := F*Real.exp 1*(3:ℝ)^(1/4:ℝ) +
    (1/(2*Real.pi))*(5*G*Real.pi*(9:ℝ)^(1/4:ℝ) +
      10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hdec := character_scale_left_decay hC hB.le hA hε hprod D
  have hheight : ∀ᶠ L : ℝ in atTop, 3 < L^B :=
    (tendsto_rpow_atTop hB).eventually (eventually_gt_atTop 3)
  filter_upwards [eventually_ge_atTop (2:ℝ), hheight, hdec] with L hL hT hleft
  intro q _ χ hq hn
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let T := L^B
  let δ := characterContourWidth A ε q (2*T)
  let W := (((q:ℝ)+2)*(T+2))^(1/4:ℝ)
  have hc : 0 < 1/L := by positivity
  have hc2 : 1/L ≤ 1/2 := (div_le_iff₀ hL0).mpr (by linarith)
  have hδ4 : δ ≤ 1/4 := by
    have hw : 1 ≤ ((q:ℝ)+2)*(2*T+2) := by
      change 3 < T at hT
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hw (show -ε ≤ 0 by linarith)
    exact (mul_le_of_le_one_right hA.le hp).trans hA4
  have hlen : δ/2+1/L ≤ 1 := by linarith
  have hLc : L*(1/L) = 1 := by field_simp
  have hp := hest q χ hn L (1/L) T hL0.le hc hc2 hT
  change ‖VerticalIntegral' (characterNormalizedPerron χ z L) (1/L)‖ ≤
    F*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*(1/L))*T^(-1/2:ℝ) +
    (1/(2*Real.pi))*((5*(G*W)*Real.exp (-(L*(δ/2))))*Real.pi +
      2*((5*(G*W)*Real.exp (L*(1/L))/(1+T^2))*(δ/2+1/L))) at hp
  rw [hLc] at hp
  have ht := character_scale_tail_bound hL1 hC hq hBt
  have hh := character_scale_horizontal_bound hL1 hC hB.le hq hBh
  have hl := hleft q hq
  have htail : F*((q:ℝ)+2)^(1/4:ℝ)*Real.exp 1*T^(-1/2:ℝ) ≤
      (F*Real.exp 1*(3:ℝ)^(1/4:ℝ))*L^(-D) := by
    calc
      _ = (F*Real.exp 1)*(((q:ℝ)+2)^(1/4:ℝ)*T^(-1/2:ℝ)) := by ring
      _ ≤ (F*Real.exp 1)*((3:ℝ)^(1/4:ℝ)*L^(-D)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hleft' : (5*(G*W)*Real.exp (-(L*(δ/2))))*Real.pi ≤
      (5*G*Real.pi*(9:ℝ)^(1/4:ℝ))*L^(-D) := by
    calc
      _ = (5*G*Real.pi)*(W*Real.exp (-(L*(δ/2)))) := by ring
      _ ≤ (5*G*Real.pi)*((9:ℝ)^(1/4:ℝ)*L^(-D)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  have hhor : 2*((5*(G*W)*Real.exp 1/(1+T^2))*(δ/2+1/L)) ≤
      (10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))*L^(-D) := by
    calc
      _ ≤ 2*(5*(G*W)*Real.exp 1/(1+T^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_of_le_one_right (by dsimp [W]; positivity) hlen
      _ = (10*G*Real.exp 1)*(W/(1+T^2)) := by ring
      _ ≤ (10*G*Real.exp 1)*((9:ℝ)^(1/4:ℝ)*L^(-D)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  apply hp.trans
  calc
    _ ≤ (F*Real.exp 1*(3:ℝ)^(1/4:ℝ))*L^(-D) + (1/(2*Real.pi))*
        ((5*G*Real.pi*(9:ℝ)^(1/4:ℝ))*L^(-D) +
          (10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))*L^(-D)) :=
      (add_le_add) htail (mul_le_mul_of_nonneg_left (add_le_add hleft' hhor) (by positivity))
    _ = K*L^(-D) := by dsimp [K]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterRieszLogBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem squarefreeCharacterRiesz_log_bound {z C D : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q:ℝ) ≤ (Real.log x)^C → χ ≠ 1 →
        ‖squarefreeCharacterRieszSum χ z x‖ ≤ K*x*(Real.log x)^(-D) := by
  obtain ⟨K,hK,h⟩ := characterPerron_log_bound hz hz1 hC hD
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually h] with x hx hh
  intro q _ χ hq hn
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hp := hh q χ hq hn
  have he := characterNormalizedPerron_riesz χ (L := Real.log x) hz hz1
    (one_div_pos.mpr hl)
  rw [Real.exp_log hx0] at he
  rw [←he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc
    _ ≤ x*(K*(Real.log x)^(-D)) := mul_le_mul_of_nonneg_left hp hx0.le
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterUnsmoothingBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem complex_norm_of_riesz_difference {A U V : ℂ} {h : ℝ} (hh : 0 < h)
    (he : ‖U-V-(h:ℂ)*A‖ ≤ h*(h+1)) :
    ‖A‖ ≤ h+1+(‖U‖+‖V‖)/h := by
  have hid : (U-V)-(U-V-(h:ℂ)*A) = (h:ℂ)*A := by ring
  have ht := norm_sub_le (U-V) (U-V-(h:ℂ)*A)
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at ht
  have huv := norm_sub_le U V
  have hb : ‖A‖*h ≤ ‖U‖+‖V‖+h*(h+1) := by linarith
  calc
    _ ≤ (‖U‖+‖V‖+h*(h+1))/h := (le_div_iff₀ hh).mpr hb
    _ = _ := by field_simp; ring

theorem squarefreeCharacterPrimitive_uniform_bound {z C H : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q:ℝ) ≤ (Real.log x)^C → χ ≠ 1 →
        ∀ y : ℝ, x ≤ y → y ≤ 2*x →
        ‖squarefreeCharacterPrimitive χ z y‖ ≤ K*x^2*(Real.log x)^(-H) := by
  obtain ⟨K,hK,hR⟩ := squarefreeCharacterRiesz_log_bound hz hz1 hC hH
  obtain ⟨X,hX⟩ := eventually_atTop.mp hR
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max X 3)] with x hx
  intro q _ χ hq hn y hxy hyx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hq' : (q:ℝ) ≤ (Real.log y)^C := hq.trans
    (Real.rpow_le_rpow hlogx.le hlog hC)
  have hb := hX y (hxX.trans hxy) q χ hq' hn
  have hp : (Real.log y)^(-H) ≤ (Real.log x)^(-H) :=
    Real.rpow_le_rpow_of_nonpos hlogx hlog (by linarith)
  have hy2 : y^2 ≤ 4*x^2 := by nlinarith
  rw [squarefreeCharacterPrimitive, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
  calc
    _ ≤ y*(K*y*(Real.log y)^(-H)) := mul_le_mul_of_nonneg_left hb hy0.le
    _ = K*y^2*(Real.log y)^(-H) := by ring
    _ ≤ K*y^2*(Real.log x)^(-H) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ K*(4*x^2)*(Real.log x)^(-H) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy2 hK.le) (Real.rpow_nonneg hlogx.le _)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterUnsmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem squarefreeCharacterSum_log_bound {z C D : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q:ℝ) ≤ (Real.log x)^C → χ ≠ 1 →
        ‖squarefreeCharacterSum χ z x‖ ≤ K*x*(Real.log x)^(-D) := by
  let B := D+1
  let H := 2*B
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨K,hK,hbound⟩ := squarefreeCharacterPrimitive_uniform_bound hz hz1 hC hH
  have hsmall := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ) < 1)).def zero_lt_one
  refine ⟨2+2*K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)), hbound, hsmall]
    with x hx hlog hb hs
  intro q _ χ hq hn
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hp : 0 < (Real.log x)^B := Real.rpow_pos_of_pos hl0 _
  have hp1 : 1 ≤ (Real.log x)^B := Real.one_le_rpow hlog hB
  have hpx : (Real.log x)^B ≤ x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0.le _),
      Real.rpow_one, abs_of_pos hx0, one_mul] using hs
  let h := x/(Real.log x)^B
  have hh : 0 < h := div_pos hx0 hp
  have hh1 : 1 ≤ h := (le_div_iff₀ hp).mpr (by simpa using hpx)
  have hhx : h ≤ x := div_le_self hx0.le hp1
  let E := K*x^2*(Real.log x)^(-H)
  have he0 : ‖squarefreeCharacterPrimitive χ z x‖ ≤ E :=
    hb q χ hq hn x le_rfl (by linarith)
  have he1 : ‖squarefreeCharacterPrimitive χ z (x+h)‖ ≤ E :=
    hb q χ hq hn (x+h) (by linarith) (by linarith)
  have hdiff : ‖squarefreeCharacterPrimitive χ z (x+h)-squarefreeCharacterPrimitive χ z x-
      (h:ℂ)*squarefreeCharacterSum χ z x‖ ≤ h*(h+1) := by
    simpa only [Complex.ofReal_add, add_sub_cancel_left] using squarefreeCharacterPrimitive_difference χ hz hz1 hx0
      (show x ≤ x+h by linarith)
  have hsum := complex_norm_of_riesz_difference hh hdiff
  have hbalance := unsmoothing_power_bound (x := x) (l := Real.log x) (B := B)
    (β := -H) (γ := 0) (μ := -D) (C := K) (M := 2) hx0 hlog hK.le (by norm_num)
    (by dsimp [H,B]; linarith) (by dsimp [B]; linarith)
  calc
    _ ≤ h+1+(‖squarefreeCharacterPrimitive χ z (x+h)‖+
        ‖squarefreeCharacterPrimitive χ z x‖)/h := hsum
    _ ≤ 2*h+2*E/h := add_le_add (by linarith)
      (div_le_div_of_nonneg_right (by linarith) hh.le)
    _ ≤ (2+2*K)*x*(Real.log x)^(-D) := by
      simpa only [Real.rpow_zero, mul_one, h, E] using hbalance

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeCharacterDischarge.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex Finset Filter

theorem squarefreeCharacterSum_norm_le_cutoff {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z Y : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hY : 0 ≤ Y) :
    ‖squarefreeCharacterSum χ z Y‖ ≤ Y := by
  unfold squarefreeCharacterSum
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊, ‖(squarefreeWeight z n:ℂ)*χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 ⌊Y⌋₊, (1:ℝ) :=
      sum_le_sum (fun n _ => squarefreeCharacterWeight_norm_le_one χ hz hz1 n)
    _ = (⌊Y⌋₊:ℝ) := by simp
    _ ≤ Y := Nat.floor_le hY

theorem squarefreeCharacterSum_all_cutoffs {z C D : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
      (q:ℝ) ≤ (Real.log Y)^C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖squarefreeCharacterSum χ z Y‖ ≤ K*Y*(Real.log Y)^(-D) := by
  obtain ⟨K,hK,h⟩ := squarefreeCharacterSum_log_bound hz hz1 hC hD
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  let Y₀ := max X 3
  let K' := max K ((Real.log Y₀)^D)
  have hKK : K ≤ K' := le_max_left _ _
  have hK' : 0 ≤ K' := hK.le.trans hKK
  have hY₀ : 3 ≤ Y₀ := le_max_right _ _
  refine ⟨K',hK',?_⟩
  intro Y hY q _ hq χ hn
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  by_cases hYY : Y₀ ≤ Y
  · have hb := hX Y ((le_max_left X 3).trans hYY) q χ hq hn
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK hY0.le) (Real.rpow_nonneg hlog.le _))
  · have hYY' : Y ≤ Y₀ := (lt_of_not_ge hYY).le
    have hp : (Real.log Y)^D ≤ K' :=
      (Real.rpow_le_rpow hlog.le (Real.log_le_log hY0 hYY') hD).trans (le_max_right _ _)
    have hfactor : 1 ≤ K'*(Real.log Y)^(-D) := by
      rw [Real.rpow_neg hlog.le, ←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hlog D)).mpr (by simpa using hp)
    calc
      _ ≤ Y := squarefreeCharacterSum_norm_le_cutoff χ hz hz1 hY0.le
      _ ≤ (K'*(Real.log Y)^(-D))*Y := by
        simpa using mul_le_mul_of_nonneg_right hfactor hY0.le
      _ = _ := by ring

theorem squarefreeCharacterEstimateInput : PublishedInputs.SquarefreeCharacterEstimateInput := by
  intro z hz C D hC hD
  have hz0 : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hz1 : z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  exact squarefreeCharacterSum_all_cutoffs hz0 hz1 hC.le hD

end JointDickman

end OAI

end
