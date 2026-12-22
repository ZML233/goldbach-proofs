import Conjectures.Goldbach.FerrLagBalancedClass.CutLimit
import Conjectures.Goldbach.FerrLagBalancedClass.CutFreq
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.PrimeWheel

/- The choice of a large prime cutoff follows Goldbach Proofs
   RedTeamBLinnikFiveShortFirstMoment.Conclusion. Factor out 3 before
   applying the parity mean, and use twice the old exponent period. -/
open Filter
open scoped Topology
namespace LagBalanced.Pivot
open Five.Line (prime_wheel extend_wheel double_ratio)

private theorem price (C A : ℝ) :
    ∀ᶠ P : ℕ in atTop,
      C*(2*(A*Real.log P))^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
  have ht : Tendsto (fun P : ℕ => Real.log (P:ℝ)^6 / (P:ℝ)^((1:ℝ)/8)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ)
        (show (0:ℝ)<1/8 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' := ht.const_mul (C*(2*A)^6)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually_le_const (by norm_num : (0:ℝ) < 1/10^14)] with P hp
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
  convert hp using 1
  ring


theorem conclude (hk : Cert.InputBound) : OrderedEstimate := by
  obtain ⟨Z,C,hZ,hC,hw⟩ := strong_lines
  obtain ⟨C₀,hC₀,hw₀⟩ := prime_wheel
  obtain ⟨K,hK,hKZ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 0.00000000375)
      ).eventually_ge_atTop Z)).exists
  obtain ⟨P,hP,⟨M,d,hM,hd,ho,hs,hp,hsmall,hbig,hu⟩,hx,hbnd⟩ :=
    ((eventually_ge_atTop (3:ℕ)).and (hw₀.and ((extend_wheel hK C₀).and
      (price C (C₀*Real.exp (4*(K+1))))))).exists
  have div := (Nat.prime_three.dvd_mul.mp (hsmall 3 Nat.prime_three hP)).resolve_left (by decide)
  obtain ⟨Q,rfl⟩ := div
  have hQ : 0 < Q := by omega
  have hc := Nat.coprime_of_squarefree_mul hs
  have hno := Nat.prime_three.coprime_iff_not_dvd.mp hc
  have hodd : Odd Q := by rw [Nat.odd_iff] at ho ⊢;omega
  have hsf := ((Nat.squarefree_mul hc).mp hs).2
  have hp' : 2^d ≡ 1 [MOD Q] := hp.of_dvd (dvd_mul_left _ _)
  obtain ⟨A,e,B,f,P',hA,hB,ha,hb,hφ⟩ := hx (2*d) (3*Q) (by omega) hM hbig hu
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero A := ⟨hA.bpos.ne'⟩
  let : NeZero B := ⟨hB.bpos.ne'⟩
  let : NeZero e := ⟨hA.dpos.ne'⟩
  let : NeZero f := ⟨hB.dpos.ne'⟩
  have odd := (ho.mul hA.odd).mul hB.odd
  have sf : Squarefree (3*Q*A*B) := (Nat.squarefree_mul hb).mpr
    ⟨(Nat.squarefree_mul ha).mpr ⟨hs,hA.sf⟩,hB.sf⟩
  have period := Five.Aux.period_prod hb (Five.Aux.period_prod ha (big_period hc hp') hA.period) hB.period
  have primes : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2*(3*Q*A*B) := by
    intro p hpr hle
    rw [← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsmall p hpr hle) A) B
  have cost : C*(((2*(3*Q*A*B):ℕ):ℝ)/(2*(3*Q*A*B)).totient)^6*
      (P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
    rw [double_ratio odd]
    refine le_trans ?_ hbnd
    gcongr
  have hd₂ : 2 ∣ 2*d*e*f := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have ht₃ : 3 ∣ 3*Q*A*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hsw := hw P (3*Q*A*B) (2*d*e*f) (by omega) odd sf period hd₂ primes cost
  apply limit odd period hd₂ ht₃
  apply fit hk hodd hsf hno hp' ht₃ hA hB ha hb
  filter_upwards [hsw] with T ht
  intro _ m _ hal hl b x h
  exact ht m hal hl b x (hKZ.trans h)
end LagBalanced.Pivot
