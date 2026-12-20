import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Remainder

open Finset Filter KcShiftP71 KcShiftP71.TypeI KcShiftTII
noncomputable section
namespace OppositeT75

private lemma mass75 (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ → ℝ,
      (∀ i : Fin m, Real.log 2 ≤ l ((i:ℕ)+1)) → Vmass71 m l ≤ K := by
  obtain ⟨C,hC,hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨(Real.log 2 + 2*C/Real.log 2)^m, by positivity, Vmass_le C hC hM m⟩

private lemma size75 {x : ℝ} {m : ℕ} {l : ℕ → ℝ}
    (hm : (1000000000000:ℝ) ≤ m) (hx : 1 < x) (hL : 1 < Real.log x)
    (hLL : 1 ≤ Real.log (Real.log x))
    (hX : 32 * (m:ℝ) * Real.log x ^ ((1:ℝ)/1000) ≤ Real.log x)
    (hf : Family x m l ((m:ℝ)/2) (1/1000)) :
    (∀ i : Fin m, Real.log 2 ≤ l ((i:ℕ)+1)) ∧
    0 ≤ Scl71 m l ∧ Scl71 m l ≤ 5 * Real.log x ∧
    ∀ A ⊆ Aset71 m l, (A.card:ℝ) ≤ 2 * x^(1/12:ℝ) := by
  classical
  have h0 : 0 < (m:ℝ)/2 := by linarith
  have hl1 : 2 ≤ l 1 := by
    have := le_mul_of_one_le_right h0.le hLL
    linarith [hf.1]
  have hl := KcShiftTII.HA.lam_one_le hf h0 hL
  have hlo : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hp : 0 < Real.log 2 := by linarith
  have hsum : 0 ≤ ∑ i ∈ Icc 1 m, l i := by
    refine sum_nonneg fun i hi => ?_
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    linarith [hl i hi1 hi2]
  have hle : ∑ i ∈ Icc 1 m, l i ≤ (m : ℝ) * Real.log x ^ ((1:ℝ)/1000) := by
    calc
      _ ≤ ∑ _i ∈ Icc 1 m, Real.log x ^ ((1:ℝ)/1000) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
        exact (KcShiftTII.HA.lam_mono hf h0 hL i m hi1 hi2 le_rfl).trans hf.2.1
      _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine ⟨fun i => by linarith [hl (i.val+1) (by omega) (by omega)],?_,?_,?_⟩
  · unfold Scl71
    positivity
  · unfold Scl71
    rw [← le_sub_iff_add_le, div_le_iff₀ hp]
    nlinarith only [hle,hX,hL, mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ 5*Real.log x-3)]
  · intro A hA
    have hsub : A ⊆ Icc 1 ⌈Real.exp (2 * ∑ i ∈ Icc 1 m, l i)⌉₊ :=
      hA.trans (filter_subset _ _)
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    have he : Real.exp (2 * ∑ i ∈ Icc 1 m, l i) ≤ x ^ (1/12:ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      apply Real.exp_le_exp.mpr
      linarith
    have hu := Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 1/12)
    refine (Nat.cast_le.mpr hc).trans ?_
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (2 * ∑ i ∈ Icc 1 m, l i)).le]

private lemma b075 {m : ℕ} (hm : (1000000000000:ℝ) ≤ m) :
    B071T70 (1/1000) (3/4) (1/1000000000) (1/100) 1 36 m ≤ (m:ℝ)/2 := by
  simp only [B071T70, max_le_iff]
  have ht : min (1:ℝ) (1/2 * (1/2 * (1/1000000000 * (m:ℝ) - 1/100) -
      (36 + 4*1 - 2*(3/4)))) ≤ 1 := min_le_left _ _
  exact ⟨⟨by linarith,by linarith⟩,by rw [div_le_iff₀ (by norm_num)]; linarith only [hm, ht]⟩

private lemma collect75 {K D S V x t : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hV : 0 ≤ V) (hv : V ≤ K) (hS : 0 ≤ S) (hs : S ≤ 5*Real.log x)
    (hx : 0 < x) (hl : 1 ≤ Real.log x) (ht : 0 ≤ t)
    (hu : t ≤ D * S * x * Real.log x ^ ((2:ℝ)-1-36/2) * Real.log (Real.log x))
    (he : x^(2/3:ℝ) ≤ x * Real.log x ^ (-(10:ℝ))) :
    V * t + x ^ (2/3:ℝ) ≤ (5*K*D+1)*x*Real.log x ^ (-(10:ℝ)) := by
  let L := Real.log x
  have hL : 0 < L := by unfold L; linarith
  have hll := Real.log_nonneg hl
  have hl' : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL]
  have ht' : t ≤ D * (5 * L) * x * L ^ ((2:ℝ)-1-36/2) * L := by
    refine hu.trans ?_
    change D * S * x * L ^ ((2:ℝ)-1-36/2) * Real.log L ≤ _
    gcongr
  calc
    _ ≤ K * (D * (5 * L) * x * L ^ ((2:ℝ)-1-36/2) * L) + x * L ^ (-(10:ℝ)) :=
      by linarith only [mul_le_mul hv ht' ht hK.le, he]
    _ = (5*K*D)*x*(L ^ ((2:ℝ)-1-36/2) * L * L) + x * L ^ (-(10:ℝ)) := by ring
    _ ≤ (5*K*D)*x*L ^ (-(10:ℝ)) + x * L ^ (-(10:ℝ)) := by
      rw [← Real.rpow_add_one hL.ne', ← Real.rpow_add_one hL.ne']
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by positivity)) le_rfl
    _ = _ := by unfold L; ring

private lemma block75 : BlockIISigmaStmtT70 :=
  cor62Sigma_to_blockIISigmaT70
    (KcShiftTII.F.perronSigmaT70
      (KcShiftTII.HA.thm23hSigma_assembleT70 KcShiftTII.HA.squareSigma
        (KcShiftTII.HB.prop33h_of_lem41T70 KcShiftTII.L41.lem41)
        (KcShiftTII.C2Red.prop34h_of_section5T70 KcShiftTII.C2Bad.minBadShiftT70
          KcShiftTII.minTransferShiftT70 KcShiftTII.C1.minContrShiftT70
          KcShiftTII.lem51 KcShiftTII.lem52)))

set_option maxHeartbeats 2000000 in
theorem vaughan75 : Vaughan75 := by
  intro m hm N hN
  have hm' : 1 ≤ m := by omega
  have hmR : (1000000000000:ℝ) ≤ m := by exact_mod_cast hm
  have hNz : N ≠ 0 := by omega
  have hev : Even N := by rcases hN with rfl|rfl <;> norm_num
  have hh : Hyp71 (1/1000) (3/4) (1/1000000000) (1/100) 1 36 m :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, hm', by linarith⟩
  obtain ⟨D,hD,x₀,_,hmain⟩ :=
    KcShiftP71.T2.typeIIPart_core75 block75
      _ _ _ _ _ _ (7/8) m hh (by norm_num) (by norm_num) (by norm_num) N hNz hev
  obtain ⟨x₁,hx₁,hlarge⟩ := KcShiftTII.HA.x_large (θ₂ := 1/1000) (ζ := 7/8)
    N (by norm_num) (by norm_num) (by norm_num) hm'
  obtain ⟨x₂,_,hp⟩ := eventually_pow_le 10 (by norm_num)
  obtain ⟨K,hK,hM⟩ := mass75 m
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).bound
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨5*K*D+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop x₁,
      eventually_ge_atTop x₂, hlog,
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
      Real.tendsto_log_atTop.eventually_ge_atTop ((4/3:ℝ)^((1-(7/8:ℝ))⁻¹))]
    with x hx0 hx1 hx2 hlt hex hrt
  obtain ⟨hx,_,_,_,hX⟩ := hlarge x hx1
  have hx' : 1 < x := by linarith
  have hL : 1 < Real.log x := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hLL : 1 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hex
  have hlog' : 4 * Real.log x ≤ x ^ (1/12:ℝ) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hlt
    linarith only [hlt]
  intro l h1 h2 h3 A Q hA hQ hr
  have hb := support75 hx'.le hr
  obtain ⟨hl,hs0,hs,hcard⟩ := size75 (l:=l) hmR hx' hL hLL hX ⟨h1,h2,h3⟩
  have hf : Fam71 x m l (B071T70 (1/1000) (3/4) (1/1000000000) (1/100) 1 36 m) (1/1000) :=
    ⟨(mul_le_mul_of_nonneg_right (b075 hmR) (by linarith : 0 ≤ Real.log (Real.log x))).trans h1, h2,h3⟩
  have hu : ∀ a : ℕ, 0 < (1:ℝ)/2 ∧ 1/2 ≤ cap75 x A a ∧ cap75 x A a ≤ 5*x := by
    intro a
    unfold cap75
    split <;> exact ⟨by norm_num, by linarith, by linarith⟩
  have hc : ∀ q, ‖coef75 Q q‖ ≤ 1 := by intro q; unfold coef75; split <;> simp
  have hw := match75 hx'.le hb (fun q hq => (hQ q hq).2.1) hA
  have ht := hmain x hx0 l hf (fun _ => 1/2) (cap75 x A) hu (coef75 Q) hc
      (weight75 N m l A Q) hw
      (fun _ h => by by_contra hn; exact not_le.mpr h (weight75_support hb hn).2)
      (fun _ h => by by_contra hn; exact not_le.mpr h (weight75_support hb hn).1)
  have hv : 0 ≤ Vmass71 m l := by
    unfold Vmass71
    exact prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hz := z_lt (7/8) (by norm_num) x hx' hrt
  exact (bridge75 hx'.le hb hA (hcard A hA) hlog' _ hz).trans
    (collect75 hK hD hv (hM l hl) hs0 hs hx hL.le (abs_nonneg _) ht (hp x hx2))

end OppositeT75
end
