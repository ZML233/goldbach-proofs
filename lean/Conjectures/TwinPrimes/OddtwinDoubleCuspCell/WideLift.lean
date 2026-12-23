import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.WideWindow

/- SPDX-License-Identifier: Apache-2.0
   Sections adapted from xiao-qiu-qiu's OddtwinSignedSieveProducts/Cusp.lean
   at 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f.
   The geometry is that of Wide.Window. Keep the original pair, energy,
   and central-term inequalities as imported theorems. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final Conjectures.Goldbach.DswProp26Analytic
open Filter FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp

noncomputable section
namespace FruitG1.Wide

section
variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
lemma choose_lengths (s : Cell n z Y H c W T h u v η r)
    (hw : Wide.Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n)) :
    ∃ b k, Lengths n z Y H (T.natDegree+c) W.natDegree b k := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅,_⟩ := hw.lengths
  have hpos : 1+(T.natDegree+c) ≤ 2*z+Y+W.natDegree := by exact_mod_cast h₁
  have hlow : z+Y+W.natDegree ≤ T.natDegree+c := by exact_mod_cast h₂
  have hhz : H < z := by
    have hlt : (H:ℝ) < z := by linarith only [h₃,hw.unit]
    exact_mod_cast hlt
  let j := 2*z+Y+W.natDegree-(T.natDegree+c)
  let b := min (j-1) ((z+H)/2)
  let k := j-1-b
  refine ⟨b,k,s.order,by exact_mod_cast h₄.le,s.freq,hhz,by exact_mod_cast h₅,hlow,
    ?_,?_,?_,?_,?_,s.rel⟩ <;> dsimp only [k,b,j] <;> omega

end

section
variable {F : Type} [Field F] [Fintype F] {n z Y H b k r s c V B : ℕ}
    {u v e : ℝ} {h W : F[X]} {ψ : AddChar F ℂ}

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
lemma fixed_J (hl : LeftBound ψ n e) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Wide.Window n z Y H V c W.natDegree e u v)
    (hrs : r+s < b) (hsk : s ≤ k) (J : M F s) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r, component ψ Y H b k W h p J D‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e-s) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨d,f,K,hd',hf,hK,heq⟩ := cut_lengths hlen hrs hsk hd
  let L (p : M F z × M F z) (D : M F r) := levelMod (p.1.val*p.2.val) W (D.val*J.val)
  have hp := pair_sum hl hr hlen.size hlen.pos hlen.short hlen.freq hlen.width hrs hsk
    hlen.mult hf hh hK heq L (fun p hp D => level_modulus hw hhw p hp D J)
  have hj : (b:ℝ)+k+1+V = 2*z+Y+W.natDegree := by exact_mod_cast hlen.dual
  have hk : (k:ℝ) = 0 ∨ (z:ℝ)+H ≤ 2*b+1 := by exact_mod_cast hlen.maximal
  have hmargin := hwin.margin hj hk (Nat.cast_nonneg _) (by exact_mod_cast hlen.width)
  rw [sum_congr rfl (fun p hp => sum_congr rfl
    (fun D _ => component_eq hψ hw hp D J hlen.freq hlen.order hrs hsk hd' hf))]
  simp only [← mul_sum]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hm := mul_le_of_le_one_left (show 0 ≤ (Fintype.card F:ℝ)^(r+k) by positivity)
    (norm_moebius_le_one J.val)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) hp
    (sq_nonneg _) (by positivity)).trans ?_
  apply (scaled_power hq hwin.unit hlen.short.le hrs hf).trans
  apply pow_le_pow_left₀ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  linarith only [hmargin,hwin.unit]

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
lemma main_bound (hl : LeftBound ψ n e) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Wide.Window n z Y H V c W.natDegree e u v) (bud : Budget F n e B) :
    ‖mainTerm ψ z Y H b k W h‖ ≤ (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-198*e) := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A := (b:ℝ)+k+2*z+Y+c-200*e
  have hsum (r : ℕ) (_ : r ∈ range b) (s : ℕ) (hs : s ∈ range (min (k+1) (b-r))) :
      ‖∑ J : M F s, ∑ p ∈ modPairs z h, ∑ D : M F r,
        component ψ Y H b k W h p J D‖ ≤ q^A := by
    have hlt := mem_range.mp hs
    refine (sum_monic _ _ (show 0 ≤ q^(A-s) by positivity) (fun J _ =>
      Wide.fixed_J hl hr hψ hw hh hhw hd hlen hwin (by omega) (by omega) J)).trans_eq ?_
    change q^s*q^(A-s) = q^A
    rw [← Real.rpow_natCast q s,← Real.rpow_add hq]
    congr 1
    ring
  have hb : (b:ℝ) ≤ q^e :=
    (Nat.cast_le.mpr (hlen.freq.le.trans hlen.size)).trans bud.count
  unfold mainTerm
  refine (sum_tame _ _ (q^e*q^A) (fun r hr => ?_)).trans ?_
  · refine (sum_tame _ _ _ (hsum r hr)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [card_range]
    exact (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))).trans hb
  · rw [card_range]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hq,← Real.rpow_add hq]
    change q^_ = q^_
    congr 1
    unfold A
    ring

end

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
lemma absorb {n z Y H V c w e u v b k q E D Z M : ℝ} (hw : Wide.Window n z Y H V c w e u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) (hb : 0 ≤ b)
    (hq : 1 < q) (h₃ : 3 ≤ q^e) (hd : D ≤ q^e)
    (hz : Z ≤ q^(2*z+2*H+Y+w+2*e)) (hm : M ≤ q^(b+k+2*z+Y+c-198*e))
    (h : q^k*E ≤ q^k*(D*q^(z+Y+(V+(k+1))+H)) + (q^b)⁻¹ * (q^k*Z+M)) :
    E ≤ q^(2*z+Y+c-2*e) := by
  have hp := zero_lt_one.trans hq
  let t := k+2*z+Y+c-3*e
  have h₁ : q^k*(D*q^(z+Y+(V+(k+1))+H)) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.diagonal hj hk,hw.unit]
  have h₂ : (q^b)⁻¹*(q^k*Z) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.zero hb,hw.unit]
  have h₄ : (q^b)⁻¹*M ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.unit]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp k)
  apply h.trans
  rw [mul_add (q^b)⁻¹]
  apply (add_le_add h₁ (add_le_add h₂ h₄)).trans
  rw [show q^t+(q^t+q^t) = 3*q^t by ring]
  apply (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ q^t)).trans_eq
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  unfold t
  ring

variable {F : Type} [Field F] [Fintype F] {n z Y H b k c V B : ℕ}
    {u v e η r : ℝ} {h W T : F[X]} {ψ : AddChar F ℂ}


set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
theorem energy_small (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (hhw : IsCoprime h W) (hd : h.natDegree ≤ n)
    (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Wide.Window n z Y H V c W.natDegree e u v) (bud : Budget F n e B)
    (hl : LeftBound ψ n e) (hr : RightBound ψ n e) :
    energy ψ z Y H V W h ≤ (Fintype.card F:ℝ)^(2*(z:ℝ)+Y+c-2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hj : (b:ℝ)+k+1+V = 2*z+Y+W.natDegree := by exact_mod_cast hlen.dual
  have hk : (k:ℝ) = 0 ∨ (z:ℝ)+H ≤ 2*b+1 := by exact_mod_cast hlen.maximal
  refine Wide.absorb hwin hj hk (Nat.cast_nonneg _) hq bud.constant
    (divisors bud hh (by omega)) (central_bound hψ hw hh bud hd hlen.size hlen.short.le Y)
    (Wide.main_bound hl hr hψ hw hh hhw hd hlen hwin bud) ?_
  simpa only [Real.rpow_natCast,← Nat.cast_one (R := ℝ),← Nat.cast_add]
    using averaged_energy hψ hw hh hlen

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8400 in
theorem amplitude_small (hψ : ψ ≠ 1) (s : Cell n z Y H c W T h u v η r)
    (hwin : Wide.Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n))
    (bud : Budget F n (η*n) B) (hl : LeftBound ψ n (η*n)) (hr : RightBound ψ n (η*n)) :
    ‖amplitude ψ z Y H c W T h‖ ≤
      (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  obtain ⟨b,k,hlen⟩ := Wide.choose_lengths s hwin
  have he := Wide.energy_small hψ s.left s.shift s.unit s.degree hlen hwin bud hl hr
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (square_bound ψ z Y H c s.right (coprime_tails s hlen.height)).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [← Real.rpow_natCast _ (Y+c),← Real.rpow_natCast _ (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring


end FruitG1.Wide
end
