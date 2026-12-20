import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CharacterRectangleLog
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterContourSeries.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set

noncomputable def characterContourSeries {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℝ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  squarefreeCharacterAnalyticFactor χ z s * Complex.exp ((z:ℂ)*f s)

theorem character_rectangle_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T))
    (hf0 : f (3/2) = primeCharacterLog χ (3/2))
    (he : ∀ s ∈ zetaOpenRectangle δ T, Complex.exp (f s) = χ.LFunction s) :
    EqOn f (primeCharacterLog χ) (zetaOpenRectangle 0 T) := by
  have hsub : zetaOpenRectangle 0 T ⊆ zetaOpenRectangle δ T := by
    intro s hs
    have hh : 1 < s.re := by simpa using hs.1.1
    exact ⟨⟨by linarith, hs.1.2⟩, hs.2⟩
  have hx : (3/2:ℂ) ∈ zetaOpenRectangle 0 T := by
    constructor <;> constructor <;> norm_num <;> linarith
  apply analytic_log_unique (zetaOpenRectangle_isOpen 0 T)
    (zetaOpenRectangle_convex 0 T).isPreconnected (hf.mono hsub)
    (fun s hs => primeCharacterLog_analyticOnNhd χ s (by simpa using hs.1.1))
    (fun s hs => (he s (hsub hs)).trans (primeCharacterLog_exp χ
      (by simpa using hs.1.1)).symm) hx hf0

theorem characterContourSeries_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z δ T : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T))
    (hf0 : f (3/2) = primeCharacterLog χ (3/2))
    (he : ∀ s ∈ zetaOpenRectangle δ T, Complex.exp (f s) = χ.LFunction s)
    {s : ℂ} (hs : s ∈ zetaOpenRectangle 0 T) :
    characterContourSeries χ z f s =
      LSeries (fun n => (squarefreeWeight z n:ℂ)*χ (n:ZMod q)) s := by
  rw [characterContourSeries, character_rectangle_log_eq χ hδ hT hf hf0 he hs]
  exact (squarefreeCharacterDirichletSeries_factorization χ hz hz1 (by simpa using hs.1.1)).symm

theorem characterContourSeries_analyticOnNhd {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z δ T : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : δ ≤ 1/4)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T)) :
    AnalyticOnNhd ℂ (characterContourSeries χ z f) (zetaOpenRectangle δ T) := by
  intro s hs
  have hre : 1/2 < s.re := by have hh : 1-δ < s.re := hs.1.1; linarith
  exact (squarefreeCharacterAnalyticFactor_analyticOnNhd χ hz hz1 s hre).mul
    ((analyticAt_const.mul (hf s hs)).cexp)

theorem characterContourSeries_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z σ C : ℝ} {f : ℂ → ℂ}
    (hG : ∀ s : ℂ, σ ≤ s.re → ‖squarefreeCharacterAnalyticFactor χ z s‖ ≤ C)
    {s : ℂ} (hs : σ ≤ s.re) (he : Complex.exp (f s) = χ.LFunction s) :
    ‖characterContourSeries χ z f s‖ ≤ C * ‖χ.LFunction s‖^z := by
  rw [characterContourSeries, norm_mul, norm_exp_real_mul_of_exp_eq z he]
  exact mul_le_mul_of_nonneg_right (hG s hs) (Real.rpow_nonneg (norm_nonneg _) _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterContourBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex

theorem characterContourSeries_small_power {z η : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ (f : ℂ → ℂ) (s : ℂ), 1-η/2 ≤ s.re →
      Complex.exp (f s) = χ.LFunction s →
      ‖characterContourSeries χ z f s‖ ≤ C * (((q:ℝ)+2)*(‖s‖+2))^η := by
  obtain ⟨G,hG,hGb⟩ := squarefreeCharacterAnalyticFactor_uniform_bound hz hz1
    (by norm_num : (1/2:ℝ) < 3/4)
  obtain ⟨K,hK,hKb⟩ := LargePrimeGaps.LFunction_norm_small_power
    (show 0 < η/2 by positivity) (show η/2 ≤ 1/2 by linarith)
  let B := max 1 K
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨G*B, mul_pos hG (lt_of_lt_of_le zero_lt_one hB), ?_⟩
  intro q _ χ hn f s hs he
  let W : ℝ := ((q:ℝ)+2)*(‖s‖+2)
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [Nat.cast_nonneg (α := ℝ) q, norm_nonneg s]
  have hWp : 1 ≤ W^η := Real.one_le_rpow hW hη.le
  have hBW : 1 ≤ B*W^η := one_le_mul_of_one_le_of_one_le hB hWp
  have hL : ‖χ.LFunction s‖ ≤ B*W^η := by
    have hb := hKb q χ hn s hs
    rw [show 2*(η/2) = η by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.rpow_nonneg (by linarith) _))
  calc
    _ ≤ G*‖χ.LFunction s‖^z := characterContourSeries_norm_le χ
      (fun t ht => hGb χ t ht) (by linarith) he
    _ ≤ G*(B*W^η)^z := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hL hz) hG.le
    _ ≤ G*(B*W^η) := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hBW hz1) hG.le
    _ = (G*B)*W^η := by ring

theorem characterContourSeries_rectangle_bound {z η : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ (f : ℂ → ℂ) (T : ℝ), 0 ≤ T → ∀ s : ℂ,
      1-η/2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      Complex.exp (f s) = χ.LFunction s →
      ‖characterContourSeries χ z f s‖ ≤ C * (((q:ℝ)+2)*(T+2))^η := by
  obtain ⟨C,hC,hb⟩ := characterContourSeries_small_power hz hz1 hη hη1
  refine ⟨C*2^η, by positivity, ?_⟩
  intro q _ χ hn f T hT s hs hs2 hi he
  have hs0 : 0 ≤ s.re := by linarith
  have hnS : ‖s‖+2 ≤ 2*(T+2) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hs0] at hh
    linarith
  have hbase : ((q:ℝ)+2)*(‖s‖+2) ≤ 2*(((q:ℝ)+2)*(T+2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hnS (show (0:ℝ) ≤ q+2 by positivity)]
  calc
    _ ≤ C*(((q:ℝ)+2)*(‖s‖+2))^η := hb q χ hn f s hs he
    _ ≤ C*(2*(((q:ℝ)+2)*(T+2)))^η := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hbase hη.le) hC.le
    _ = (C*2^η)*(((q:ℝ)+2)*(T+2))^η := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterRectangleBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem characterContourSeries_closed_rectangle_bound {z η : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ δ c T : ℝ, 0 < δ → δ ≤ η → c ≤ 1/2 → 0 < T →
      ∀ f : ℂ → ℂ,
      (∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = χ.LFunction s) →
      ∀ w : ℂ, -δ/2 ≤ w.re → w.re ≤ c → |w.im| ≤ T →
      ‖characterContourSeries χ z f (1+w)‖ ≤ C*(((q:ℝ)+2)*(T+2))^η := by
  obtain ⟨C,hC,hb⟩ := characterContourSeries_rectangle_bound hz hz1 hη hη1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn δ c T hδ hδη hc hT f he w hw hwc hwi
  have hmem : 1+w ∈ zetaOpenRectangle δ (2*T) := by
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧
      (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re, one_re, add_im, one_im, zero_add]
    obtain ⟨hwmin,hwmax⟩ := abs_le.mp hwi
    constructor <;> constructor <;> linarith
  apply hb q χ hn f T hT.le (1+w) _ _ _ (he (1+w) hmem)
  · simp only [add_re, one_re]
    linarith
  · simp only [add_re, one_re]
    linarith
  · simpa only [add_im, one_im, zero_add] using hwi

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterLogScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem modulus_add_two_le {L C : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hq : (q:ℝ) ≤ L^C) :
    (q:ℝ)+2 ≤ 3*L^C := by
  have hp := Real.one_le_rpow hL hC
  linarith

theorem character_scale_product_bound {L C B : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : (q:ℝ) ≤ L^C) :
    ((q:ℝ)+2)*(2*L^B+2) ≤ 12*L^(C+B) := by
  have hq' := modulus_add_two_le hL hC hq
  have hp := Real.one_le_rpow hL hB
  have ht : 2*L^B+2 ≤ 4*L^B := by linarith
  calc
    _ ≤ (3*L^C)*(4*L^B) := mul_le_mul hq' ht (by positivity) (by positivity)
    _ = 12*L^(C+B) := by rw [Real.rpow_add (by linarith : 0 < L)]; ring

theorem character_scale_width_lower {L C B A ε : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hq : (q:ℝ) ≤ L^C) :
    A*(12:ℝ)^(-ε)*L^(-(C+B)*ε) ≤ characterContourWidth A ε q (2*L^B) := by
  have hprod := character_scale_product_bound hL hC hB hq
  have hp : (12*L^(C+B))^(-ε) ≤ (((q:ℝ)+2)*(2*L^B+2))^(-ε) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by linarith)
  have he : (12*L^(C+B))^(-ε) = (12:ℝ)^(-ε)*L^(-(C+B)*ε) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ←Real.rpow_mul (by linarith : 0 ≤ L)]
    congr 2
    ring
  rw [he] at hp
  simpa only [characterContourWidth, mul_assoc] using mul_le_mul_of_nonneg_left hp hA

theorem character_scale_width_sqrt_growth {L C B A ε : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hq : (q:ℝ) ≤ L^C) (he : (C+B)*ε = 1/2) :
    (A*(12:ℝ)^(-ε)/2)*L^(1/2:ℝ) ≤
      L*(characterContourWidth A ε q (2*L^B)/2) := by
  have h := mul_le_mul_of_nonneg_left (character_scale_width_lower hL hC hB hA hε hq)
    (show 0 ≤ L/2 by linarith)
  have hexp : -(C+B)*ε = -(1/2:ℝ) := by linarith
  rw [hexp] at h
  have hp : L*L^(-(1/2:ℝ)) = L^(1/2:ℝ) := by
    nth_rw 1 [←Real.rpow_one L]
    rw [←Real.rpow_add (by linarith : 0 < L)]
    norm_num
  calc
    _ = (L/2)*(A*(12:ℝ)^(-ε)*L^(-(1/2:ℝ))) := by rw [←hp]; ring
    _ ≤ (L/2)*characterContourWidth A ε q (2*L^B) := h
    _ = _ := by ring

theorem character_scale_tail_bound {L C B D : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hq : (q:ℝ) ≤ L^C)
    (he : C/4-B/2 ≤ -D) :
    ((q:ℝ)+2)^(1/4:ℝ)*(L^B)^(-1/2:ℝ) ≤ (3:ℝ)^(1/4:ℝ)*L^(-D) := by
  have hq' := Real.rpow_le_rpow (show (0:ℝ) ≤ q+2 by positivity)
    (modulus_add_two_le hL hC hq) (by norm_num : (0:ℝ) ≤ 1/4)
  calc
    _ ≤ (3*L^C)^(1/4:ℝ)*(L^B)^(-1/2:ℝ) :=
      mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg (by positivity) _)
    _ = (3:ℝ)^(1/4:ℝ)*L^(C/4-B/2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ←Real.rpow_mul (by linarith : 0 ≤ L), ←Real.rpow_mul (by linarith : 0 ≤ L),
        mul_assoc, ←Real.rpow_add (by linarith : 0 < L)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL he) (by positivity)

theorem character_scale_horizontal_bound {L C B D : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : (q:ℝ) ≤ L^C)
    (he : C/4-7*B/4 ≤ -D) :
    (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ)/(1+(L^B)^2) ≤ (9:ℝ)^(1/4:ℝ)*L^(-D) := by
  have hL0 : 0 < L := by linarith
  have hq' := modulus_add_two_le hL hC hq
  have hpow : 1 ≤ L^B := Real.one_le_rpow hL hB
  have ht : L^B+2 ≤ 3*L^B := by linarith
  have hprod : ((q:ℝ)+2)*(L^B+2) ≤ 9*L^(C+B) := by
    calc
      _ ≤ (3*L^C)*(3*L^B) := mul_le_mul hq' ht (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add hL0]; ring
  have hsquare : (L^B)^2 = L^(2*B) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hL0.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  calc
    _ ≤ (9*L^(C+B))^(1/4:ℝ)/(L^B)^2 := div_le_div₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) hprod (by norm_num)) (by positivity) (by linarith [sq_nonneg (L^B)])
    _ = (9:ℝ)^(1/4:ℝ)*L^(C/4-7*B/4) := by
      rw [hsquare, Real.mul_rpow (by norm_num) (by positivity), ←Real.rpow_mul hL0.le,
        mul_div_assoc, ←Real.rpow_sub hL0]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL he) (by positivity)

theorem character_scale_exponents {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    let B := 2*D+C+10
    0 < B ∧ C/4-B/2 ≤ -D ∧ C/4-7*B/4 ≤ -D := by
  dsimp only
  constructor
  · linarith
  constructor <;> linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterScaleDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics
open scoped Topology

theorem rpow_mul_stretched_exp_isLittleO {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (p b : ℝ) :
    (fun L : ℝ => L^p*Real.exp (-a*L^α)) =o[atTop] (fun L => L^b) := by
  have h := (isBigO_refl (fun L : ℝ => L^p) atTop).mul_isLittleO
    (stretched_exp_isLittleO_rpow ha hα (b-p))
  apply h.congr' (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [←Real.rpow_add hL]
  congr 1
  ring

theorem character_scale_majorant_bound {L C B : ℝ} {q : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : (q:ℝ) ≤ L^C) :
    (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ) ≤ (9:ℝ)^(1/4:ℝ)*L^((C+B)/4) := by
  have hp := Real.one_le_rpow hL hB
  have ht : L^B+2 ≤ 3*L^B := by linarith
  have hprod : ((q:ℝ)+2)*(L^B+2) ≤ 9*L^(C+B) := by
    calc
      _ ≤ (3*L^C)*(3*L^B) := mul_le_mul (modulus_add_two_le hL hC hq) ht
        (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add (by linarith : 0 < L)]; ring
  calc
    _ ≤ (9*L^(C+B))^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hprod (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ←Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 2
      ring

theorem character_scale_left_decay {C B A ε : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 < A) (hε : 0 < ε)
    (he : (C+B)*ε = 1/2) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ L^C →
      (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ)*
        Real.exp (-(L*(characterContourWidth A ε q (2*L^B)/2))) ≤
      (9:ℝ)^(1/4:ℝ)*L^(-D) := by
  let a := A*(12:ℝ)^(-ε)/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hdec := rpow_mul_stretched_exp_isLittleO ha (by norm_num : (0:ℝ) < 1/2)
    ((C+B)/4) (-D)
  filter_upwards [eventually_ge_atTop (1:ℝ), hdec.def zero_lt_one] with L hL hdecL
  intro q hq
  have hLL : 0 < L := by linarith
  have hdecL' : L^((C+B)/4)*Real.exp (-a*L^(1/2:ℝ)) ≤ L^(-D) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L^((C+B)/4)*
      Real.exp (-a*L^(1/2:ℝ)) by positivity),
      abs_of_nonneg (Real.rpow_nonneg hLL.le _), one_mul] using hdecL
  have hg := character_scale_width_sqrt_growth hL hC hB hA.le hε.le hq he
  have hExp : Real.exp (-(L*(characterContourWidth A ε q (2*L^B)/2))) ≤
      Real.exp (-a*L^(1/2:ℝ)) := Real.exp_le_exp.mpr (by dsimp [a]; linarith)
  calc
    _ ≤ ((9:ℝ)^(1/4:ℝ)*L^((C+B)/4))*Real.exp (-a*L^(1/2:ℝ)) :=
      mul_le_mul (character_scale_majorant_bound hL hC hB hq) hExp
        (Real.exp_pos _).le (by positivity)
    _ = (9:ℝ)^(1/4:ℝ)*(L^((C+B)/4)*Real.exp (-a*L^(1/2:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecL' (by positivity)

theorem character_scale_choose {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ε ≤ 1 ∧ (C+B)*ε = 1/2 ∧
      C/4-B/2 ≤ -D ∧ C/4-7*B/4 ≤ -D := by
  let B := 2*D+C+10
  have hB : 0 < B := by dsimp [B]; linarith
  have hCB : 0 < C+B := by linarith
  refine ⟨B,1/(2*(C+B)),hB,by positivity,?_,?_,?_,?_⟩
  · apply (div_le_one (by positivity : 0 < 2*(C+B))).mpr
    dsimp [B]
    linarith
  · field_simp
  · dsimp [B]; linarith
  · dsimp [B]; linarith

end JointDickman

end OAI

end
