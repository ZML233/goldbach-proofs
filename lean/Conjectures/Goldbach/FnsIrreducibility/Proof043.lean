import Conjectures.Erdos.Oai14Beal.CyclicPart01

/- WideArch13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal.Cyclic Real

section
variable {U V M X Y : ℝ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in

private theorem farLow (hU : 0 ≤ U) (hV : 0 < V) (huv : U ≤ 1/256*V)
    (hx : V^3-U^3 ≤ X) (hy : 9*V^3-U^3 ≤ Y) (ha : X*Y^3 ≤ 64*M)
    (hd : M ≤ 2^270*U^9*V^3) : (U+V)^108 * V ≤ M^9*U := by
  have h3 := pow_le_pow_left₀ hU huv 3
  have hp := pow_pos hV 3
  have hX : 99/100*V^3 ≤ X := by linarith only [h3,hp,hx]
  have hY : 899/100*V^3 ≤ Y := by linarith only [h3,hp,hy]
  have hm : 11*V^12 ≤ M := by
    have cmp := (mul_le_mul hX (pow_le_pow_left₀ (by positivity) hY 3)
      (by positivity) ((show 0 ≤ 99/100*V^3 by positivity).trans hX)).trans ha
    linarith only [cmp,pow_pos hV 12]
  have h0 : V ≤ 2^30*U := by
    by_contra! h
    have h9 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le 9) hp.le
    rw [mul_pow] at h9
    rw [show (2:ℝ)^270 = (2^30)^9 from pow_mul 2 30 9] at hd
    linarith only [h9,hd,hm,pow_pos hV 12]
  have hc : (257/256:ℝ)^108 * 2^30 ≤ 11^9 := by norm_num
  calc
    _ ≤ (257/256*V)^108 * (2^30*U) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [huv] : U+V ≤ 257/256*V) 108)
        h0 hV.le (by positivity)
    _ = ((257/256)^108 * 2^30) * (V^108*U) := by ring
    _ ≤ 11^9 * (V^108*U) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (11*V^12)^9 * U := by ring
    _ ≤ M^9 * U := by gcongr
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in

private theorem farMiddle (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 2^174*U^9*V^3 ≤ M)
    (a b : ℝ) (ha : U+V ≤ a*U) (hb : U+V ≤ b*V) (hc : a^82*b^26 ≤ (2^174)^9) :
    (U+V)^108 * V ≤ M^9*U := by
  have h := add_nonneg hU hV
  have t := mul_le_mul (pow_le_pow_left₀ h ha 82) (pow_le_pow_left₀ h hb 26)
    (pow_nonneg h 26) (pow_nonneg (h.trans ha) 82)
  rw [← pow_add, mul_pow, mul_pow] at t
  calc
    _ ≤ a^82*U^82*(b^26*V^26)*V := mul_le_mul_of_nonneg_right t hV
    _ = (a^82*b^26)*(U^82*V^27) := by ring
    _ ≤ (2^174)^9*(U^82*V^27) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2^174*U^9*V^3)^9*U := by ring
    _ ≤ M^9*U := by gcongr
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in

private theorem farHigh (hU : 0 ≤ U) (hV : 0 ≤ V) (huv : 2^55*V ≤ U)
    (hx : U^3-V^3 ≤ X) (hy : U^3-9*V^3 ≤ Y) (ha : X*Y^3 ≤ 64*M) :
    (U+V)^108 * V ≤ M^9*U := by
  have hu : 1000*V ≤ U := by linarith
  have h3 := pow_le_pow_left₀ (by positivity) hu 3
  have hp := pow_nonneg hV 3
  have hX : 999/1000*U^3 ≤ X := by linarith only [h3,hp,hx]
  have hY : 999/1000*U^3 ≤ Y := by linarith only [h3,hp,hy]
  have hm : U^12/65 ≤ M := by
    have cmp := (mul_le_mul hX (pow_le_pow_left₀ (by positivity) hY 3)
      (by positivity) ((show 0 ≤ 999/1000*U^3 by positivity).trans hX)).trans ha
    linarith only [cmp,pow_nonneg hU 12]
  have hM : 0 ≤ M := (by positivity : (0:ℝ) ≤ U^12/65).trans hm
  have hs : U+V ≤ 1001/1000*U := by linarith only [hu]
  calc
    _ ≤ (1001/1000*U)^108 * V :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hU hV) hs 108) hV
    _ = (1001/1000)^108*U^108*V := by ring
    _ ≤ (2^55/65^9)*U^108*V := by gcongr; norm_num
    _ = (U^12/65)^9*(2^55*V) := by ring
    _ ≤ M^9 * U := by gcongr

end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in

private lemma normTwoThirds (a : ℂ) : (‖a‖ ^ ((2:ℝ)/3))^3 = ‖a‖^2 := by
  rw [← rpow_mul_natCast (norm_nonneg a)]
  norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in

theorem archWide {a b θ : ℂ} {M : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hθ : θ^108 = b/a)
    (hc : 2^174*‖a^6*b^2‖ ≤ M) (hd : M ≤ 2^270*‖a^6*b^2‖)
    (ha : ‖(a^2-b^2)*(a^2-9*b^2)^3‖ ≤ 64*M) :
    log (‖θ*a‖^((2:ℝ)/Shape.hex.n) + ‖θ*b‖^((2:ℝ)/Shape.hex.n)) ≤
      log M / 12 := by
  let U := ‖a‖ ^ ((2:ℝ)/3)
  let V := ‖b‖ ^ ((2:ℝ)/3)
  let T := ‖θ‖ ^ ((2:ℝ)/3)
  have hU : 0 < U := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _
  have hV : 0 < V := Real.rpow_pos_of_pos (norm_pos_iff.mpr hb0) _
  have a3 : U^3 = ‖a‖^2 := normTwoThirds a
  have b3 : V^3 = ‖b‖^2 := normTwoThirds b
  have hnorm : ‖a^6*b^2‖ = U^9*V^3 := by
    rw [norm_mul,norm_pow,norm_pow,show (9:ℕ) = 3*3 by rfl, pow_mul U, a3, b3, ← pow_mul]
  rw [hnorm,←mul_assoc] at hc hd
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hc
  rw [norm_mul,norm_pow] at ha
  have h : (U+V)^108*V ≤ M^9*U := by
    rcases le_total U (1/256*V) with h0|h0
    · apply farLow hU.le hV h0 _ _ ha hd
      · rw [a3,b3,← norm_pow a, ← norm_pow b, norm_sub_rev]
        exact norm_sub_norm_le _ _
      · rw [a3,b3,← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul,norm_sub_rev]
        exact norm_sub_norm_le _ _
    rcases le_total U (2*V) with h1|h1
    · exact farMiddle hU.le hV.le hc 257 3 (by linarith) (by linarith) (by norm_num)
    rcases le_total U (2^55*V) with h2|h2
    · exact farMiddle hU.le hV.le hc (3/2) (2^55+1) (by linarith) (by linarith) (by norm_num)
    apply farHigh hU.le hV.le h2 _ _ ha
    · rw [a3,b3,← norm_pow a, ← norm_pow b]
      exact norm_sub_norm_le _ _
    · rw [a3,b3,← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul]
      exact norm_sub_norm_le _ _
  have hbal : T^108 * U = V := by
    dsimp only [T,U,V]
    rw [← Real.rpow_mul_natCast (norm_nonneg θ), mul_comm ((2:ℝ)/3),
       Real.rpow_natCast_mul (norm_nonneg θ),
       ← Real.mul_rpow (pow_nonneg (norm_nonneg θ) _) (norm_nonneg a), ← norm_pow θ,
       ← norm_mul, hθ, div_mul_cancel₀ _ ha0]
  have ht : θ ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by decide : (108:ℕ) ≠ 0)] at hθ
    exact div_ne_zero hb0 ha0 hθ.symm
  have hT : 0 < T := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  have hcost : (T*(U+V))^108 ≤ M^9 := by
    apply le_of_mul_le_mul_right _ hU
    rw [mul_pow, mul_comm (T^108), mul_assoc, hbal]
    exact h
  have r := log_le_log (pow_pos (mul_pos hT (add_pos hU hV)) 108) hcost
  rw [log_pow,log_pow] at r
  norm_num only [Shape.n,Nat.cast_ofNat] at r ⊢
  rw [norm_mul, norm_mul, mul_rpow (norm_nonneg θ) (norm_nonneg a),
    mul_rpow (norm_nonneg θ) (norm_nonneg b), ←mul_add]
  change log (T*(U+V)) ≤ log M / 12
  linarith only [r]

end CubeprimeHeight
end
end
