import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Num
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Final
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SBad
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Main
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Scale

/-
Adapted from the verified Goldbach formalization KcShiftProp71WeightedCount by shuaijunchen2-bit
and its supporting modules. Public source revision 1f52a4418.
The new estimates use the full product scale and the actual slot exponent.
-/

section

namespace KcThm26.CM.KSC
noncomputable section

theorem raw_numST70 {L ms sl fs B t ϱ ιk : ℝ} {k : ℕ} (hL : 1 ≤ L)
    (hm : ms ≤ 2 * k * L ^ ϱ) (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L ^ (2 * ϱ)) (hsl : L ^ ιk ≤ sl)
    (hexp : ϱ - ιk ≤ -2 * t) (hfs : B * Real.log L ≤ fs) (hB : 2 * ϱ * (k : ℝ) - B / 4 ≤ -2 * t) :
    ms / sl + 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ (2 * k + 100) * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hp : 0 < L ^ ιk := Real.rpow_pos_of_pos hLpos _
  have h1 : ms / sl ≤ 2 * k * L ^ (-2 * t) := by
    calc ms / sl ≤ ms / L ^ ιk := div_le_div_of_nonneg_left hm0 hp hsl
      _ ≤ 2 * k * L ^ ϱ / L ^ ιk := div_le_div_of_nonneg_right hm hp.le
      _ = 2 * k * L ^ (ϱ - ιk) := by rw [Real.rpow_sub hLpos]; ring
      _ ≤ 2 * k * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hexp)
          positivity
  have h2 : 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (-2 * t) := by
    have e1 := pow_nat_le_rpow hm0 hm1 k
    rw [← Real.rpow_mul hLpos.le] at e1
    have e2 := rpow_of_le_logS hLpos hfs 4 (by norm_num)
    calc 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (2 * ϱ * (k : ℝ)) * L ^ (-B / 4) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 (by norm_num)) e2 (Real.exp_pos _).le
          positivity
      _ = 100 * L ^ (2 * ϱ * (k : ℝ) - B / 4) := by
          rw [mul_assoc, ← Real.rpow_add hLpos]; ring_nf
      _ ≤ 100 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
          norm_num
  have : (2 * (k : ℝ) + 100) * L ^ (-2 * t) = 2 * k * L ^ (-2 * t) + 100 * L ^ (-2 * t) := by ring
  rw [this]
  linarith

theorem maj_numST70 {L Y fs A B t K2 ms ϱ : ℝ} {k : ℕ} (hL : 1 ≤ L) (hK2 : 0 ≤ K2) (hA0 : 0 ≤ A)
    (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L ^ (2 * ϱ)) (hfs : B * Real.log L ≤ fs)
    (hY : L ^ (B - 1) ≤ Y) (hB : 6 * A + 4 * ϱ * (k : ℝ) - (B - 1) / 5 ≤ -2 * t) (hB1 : 1 ≤ B) :
    (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
      (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k) ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hQ : K2 * (L ^ A) ^ 3 * (ms + 1) ^ k ≤ K2 * L ^ (3 * A + 2 * ϱ * (k : ℝ)) := by
    have e1 : (L ^ A) ^ 3 = L ^ (3 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
    rw [e1, Real.rpow_add hLpos, ← mul_assoc]
    have hh := pow_nat_le_rpow hm0 hm1 k
    rw [← Real.rpow_mul hLpos.le] at hh
    exact mul_le_mul_of_nonneg_left hh
      (mul_nonneg hK2 (Real.rpow_pos_of_pos hLpos _).le)
  have hQ0 : 0 ≤ K2 * (L ^ A) ^ 3 * (ms + 1) ^ k := by
    have := (Real.rpow_pos_of_pos hLpos A).le
    positivity
  have hmaj : 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) ≤ 3 * L ^ (-(B - 1) / 5) := by
    have e1 := rpow_of_le_logS hLpos hfs 1 one_pos
    rw [div_one, div_one] at e1
    have e2 : L ^ (-B) ≤ L ^ (-(B - 1) / 5) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have e3 : Y ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B - 1) / 5) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY
        (by norm_num : -(1 : ℝ) / 5 ≤ 0)
      rw [← Real.rpow_mul hLpos.le] at h
      convert h using 2
      ring
    linarith
  have hmaj0 : 0 ≤ 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) := by
    have : 0 ≤ Y := le_trans (Real.rpow_pos_of_pos hLpos _).le hY
    positivity
  calc (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
        (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k)
      ≤ (K2 * L ^ (3 * A + 2 * ϱ * (k : ℝ)) * (3 * L ^ (-(B - 1) / 5))) * (K2 * L ^ (3 * A + 2 * ϱ * (k : ℝ))) := by
        apply mul_le_mul (mul_le_mul hQ hmaj hmaj0 (by positivity)) hQ hQ0
        have := (Real.rpow_pos_of_pos hLpos (-(B - 1) / 5)).le
        positivity
    _ = 3 * K2 ^ 2 * (L ^ (3 * A + 2 * ϱ * (k : ℝ)) * L ^ (3 * A + 2 * ϱ * (k : ℝ)) * L ^ (-(B - 1) / 5)) := by ring
    _ = 3 * K2 ^ 2 * L ^ (6 * A + 4 * ϱ * (k : ℝ) - (B - 1) / 5) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 2
        ring
    _ ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
        positivity
end
end KcThm26.CM.KSC

end

section

namespace KcThm26.CM.KSC
noncomputable section
open ChowlaRUON ChowlaRMC KcThm26.CM Classical

set_option maxHeartbeats 4000000 in

theorem minContrShift_auxT70 : KcShiftTII.MinContrShiftStmtT70 := by
  intro θ₂ ζ ι ϱ hMP E₀ t A₀ k hE₀ hE₀t htA hk1 hιk η ψ hη hψ δ _hδ _hδ' N _hN
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, _hι, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA0 : 0 ≤ A₀ := by linarith
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  set Bm : ℝ := 10 * (4 * ϱ * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hkϱ : 0 ≤ ϱ * (k : ℝ) := by positivity
  have hBpos : 0 < Bm := by rw [hBm]; linarith
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1
    with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 8 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ ϱ ∧ 5 ≤ L ^ (1 - θ₂) ∧ 40 ≤ Bm * Real.log L :=
    (Filter.eventually_ge_atTop 8).and (((tendsto_rpow_atTop hg0).eventually_ge_atTop K1).and
      (((tendsto_rpow_atTop hϱ0).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5).and
      ((Real.tendsto_log_atTop.const_mul_atTop hBpos).eventually_ge_atTop 40))))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 8)), le_max_left _ _, ?_⟩
  intro x hx lam hF M₁ M₂ Y D hMR h hh Wbox _hW0 _hWup s hs t₀ ht₀ r hr
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 8) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 8 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 8)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hL8, hK1, hc3, hc4, hc5⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hx1 : 1 ≤ x := by
    rw [← hxL]; exact Real.one_le_exp (by linarith)
  have h40 : 40 ≤ lam 1 := hc5.trans hF.1
  obtain ⟨hmono, hseven, hsum⟩ := fam_facts hk1 h40 hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLθ : 5 * L ^ θ₂ ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg hLpos.le θ₂)
    rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
  have hfl : 5 * x - 1 ≤ (Nat.floor (5 * x) : ℝ) := by
    have := Nat.lt_floor_add_one (5 * x); linarith
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := (Nat.cast_nonneg (α := ℝ) N.natAbs)
    linarith
  have hgs : GoodScaleS x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · unfold sc
      rw [if_pos]
      intro i hi
      have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hp := hmono (i + 1) (by omega) (by omega)
      linarith
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j) := by
    have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p,
        p ∈ KcShiftTII.markSet x N k lam i → p ∉ KcShiftTII.markSet x N k lam j := by
      intro i j hlt p hi hj
      rw [mem_markSetS] at hi hj
      have h7 := hseven ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp := hmono ((i : ℕ) + 1) (by omega) (by omega)
      have : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hi.2.2.2, hj.2.2.1]
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt p hi hj
    · exact key j i hgt p hj hi
  obtain ⟨_, _, _, _, hY1, hAYne, hD1, _, _⟩ := hMR
  obtain ⟨a, ha⟩ := hAYne
  unfold KcShiftTII.AY at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (inA_iff_prodS hdisj a).mp haY.2
  have hfm := fun i => mem_markSetS.mp (hf i)
  have ha_up : (a : ℝ) ≤ Real.exp (L - 1) := by
    have hle : (a : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      calc ∏ i, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfm i).2.2.2)
        _ = _ := (Real.exp_sum _ _).symm
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
  have haY4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log Y + 1 ≤ L := by
    have := Real.log_le_log hYpos (hYa.trans ha_up)
    rw [Real.log_exp] at this
    linarith
  have hYx : (Y : ℝ) ≤ x := by
    calc (Y : ℝ) ≤ Real.exp (L - 1) := hYa.trans ha_up
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = x := hxL
  have hYH : 4 * Y ≤ Hx x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_Hx x N)
  have hYlo : L ^ (Bm - 1) ≤ Y := by
    have hk0' : 0 < k := by omega
    have hdvd : f ⟨0, hk0'⟩ ∣ a := by
      rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hapos : 0 < a := by
      rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
    have hle : (f ⟨0, hk0'⟩ : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f ⟨0, hk0'⟩ : ℝ) := by simpa using (hfm ⟨0, hk0'⟩).2.2.1
    have hexp : L ^ Bm ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      linarith
    have hsplit : L ^ Bm = L ^ (Bm - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']; ring_nf
    have hp := Real.rpow_nonneg hLpos.le (Bm - 1)
    nlinarith
  set P := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := by
    show 4 ≤ Hx x N
    omega
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hT : 40 ≤ lam (j + 1) := le_trans h40 (hmono (j + 1) (by omega) (by omega))
    have hfull := VJ_sum_inv_primes_exp_interval_ge hT
    have hsub : (Finset.Icc 1 ⌊Real.exp (2 * lam (j + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam (j + 1)) < (p : ℝ)) ⊆ Pj lam (Hx x N) j := by
      intro p hp
      obtain ⟨hpI, hpr, hlo⟩ := Finset.mem_filter.mp hp
      have hple : (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (Real.exp_pos _).le)
      have hpM : (p : ℝ) ≤ Mx x N := hple.trans (exp_two_le hgs hjk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, ?_⟩,
        hpr, not_dvd_Hx hgs hjk hpr hlo, ?_, ?_⟩
      · exact (show p ≤ Mx x N by exact_mod_cast hpM).trans (Mx_le_Hx x N)
      · rw [hgs.1 j hjk]; exact hlo
      · rw [hgs.1 j hjk]; exact hple
    calc (1 : ℝ) / 30 ≤ 1 / 24 := by norm_num
      _ ≤ _ := hfull
      _ ≤ Vj lam (Hx x N) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : P.Jp.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold SMP.firstScale
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have := Real.rpow_nonneg hLpos.le A₀
    nlinarith
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (Hx x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith
    exact absorb_unlS (by linarith) hCu htA hA0 hY10 hlogY (by linarith)
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    push_cast
    show (k : ℝ) * (2 * (P.R : ℝ)) ≤ _
    nlinarith
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L ^ (2 * ϱ) := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, ← two_mul] at h5
    nlinarith
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    show L ^ (ι * k) ≤ (((KcShiftTII.Jpar x ι + 1) ^ k : ℕ) : ℝ)
    have hJ : L ^ ι ≤ (KcShiftTII.Jpar x ι : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ k
  have hraw := raw_numST70 (k := k) (t := t) hL1 hm (Nat.cast_nonneg _) hm1 hsl (by linarith) hfsB
    (by rw [hBm]; linarith)
  have hraw' : P.rawSaving (P.k * (2 * P.R)) ≤ (2 * k + 100) * L ^ (-2 * t) := hraw
  have hraw0 : 0 ≤ P.rawSaving (P.k * (2 * P.R)) := by unfold SMP.rawSaving; positivity
  have hK1a : 1 ≤ K1 := by
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    have : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith
  have hgt : t - E₀ ≤ 2 * t := by linarith
  have hL2t : K1 ≤ L ^ (2 * t) := hK1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hgt)
  have hraw1 : P.rawSaving (P.k * (2 * P.R)) ≤ 1 := by
    refine hraw'.trans ?_
    have hkk : 2 * (k : ℝ) + 100 ≤ L ^ (2 * t) := by
      refine le_trans ?_ hL2t
      have : 0 ≤ ((180 : ℝ) ^ k) ^ 2 := by positivity
      have h1 : 1 ≤ ((180 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; nlinarith
    have e : L ^ (2 * t) * L ^ (-2 * t) = 1 := by
      rw [← Real.rpow_add hLpos]; simp
    have := Real.rpow_pos_of_pos hLpos (-2 * t)
    nlinarith
  have hrawRC : ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
      ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    have hc : (0 : ℝ) ≤ (180 : ℝ) ^ k := by positivity
    have hrl := Real.rpow_pos_of_pos hLpos (-2 * t)
    calc ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
          ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R))))
        ≤ ((180 : ℝ) ^ k * ((2 * k + 100) * L ^ (-2 * t))) * ((180 : ℝ) ^ k * 34) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hraw' hc)
            (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity) (by positivity)
      _ = (36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100)) / 36 * L ^ (-2 * t) := by ring
      _ ≤ K1 / 36 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          have : 0 ≤ 108 * K2 ^ 2 := by positivity
          rw [hK1def]; linarith
  have hmaj := maj_numST70 (ϱ := ϱ) (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm]; linarith) (by rw [hBm]; linarith)
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    rw [hK1def]; linarith
  have hbound := moment_stepS P (E := E₀) hH4 hsc hv hηb hψe hψb hh hψ0 hL6 hP1 hYH h40' hun
    hrawRC hmajRC
  rw [moment_eqS η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf
end
end KcThm26.CM.KSC

namespace KcShiftTII.C1

theorem minContrShiftT70 : MinContrShiftStmtT70 := KcThm26.CM.KSC.minContrShift_auxT70
end KcShiftTII.C1

end

section

namespace KcShiftTII.C2Bad
open KcShiftTII

set_option maxHeartbeats 4000000 in

theorem minBadShiftT70 : MinBadShiftStmtT70 := by
  classical
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ₂, hθ₂h, hθζ, hζ1, _hζh, hι, hsum, hϱ, hδ0, hδ1, hC, hE, _hζβ, hF0, hk, hιk⟩ := hP
  have htp : Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by
      nlinarith
    have h2 : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
      lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par; linarith
  have hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0parT70 δ C E ζ ζβ ι ϱ k := by
    unfold B0parT70
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hB₀' : 12 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0parT70 δ C E ζ ζβ ι ϱ k := by
    have hδ3 : δ ^ 3 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ hδ0.le hδ1 3
      norm_num at this; linarith
    have hδ3p : 0 < δ ^ 3 := by positivity
    have hkι : 0 ≤ (k : ℝ) * ι := by positivity
    have hpos : 0 < 4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) * ι + 3 := by
      unfold A2par; nlinarith
    have h3 : 4800 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) * ι + 3) ≤
        600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) * ι + 3) / δ ^ 3 := by
      rw [le_div_iff₀ hδ3p]; nlinarith
    have h4 : 600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) * ι + 3) / δ ^ 3 ≤
        B0parT70 δ C E ζ ζβ ι ϱ k := by
      unfold B0parT70; exact le_max_right _ _
    have hι1 : ι < 1 := by linarith
    have hιk : (k : ℝ) * ι ≤ (k : ℝ) := by nlinarith
    have hA2 : A2par C E ζ ζβ ι ϱ k = (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 +
        A0par C E ζ ζβ ι ϱ k + 4 * C + 4) / 2 := by unfold A2par; ring
    rw [hA2] at h3 h4
    linarith
  have hB₀2 : 2 ≤ B0parT70 δ C E ζ ζβ ι ϱ k := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  obtain ⟨c₀, C_F, hc₀, hC_F, X₇, hcell⟩ :=
    KcThm26.BadB.Sh.cellProp_of_fiber C1.fiberEquiShift hδ0 N hN
  obtain ⟨X₀, _hX₀, hcore⟩ := KcThm26.BadB.Sh.bad_core (ι := ι) (ζ := ζ) (δ := δ) (η := η)
    (ψ := ψ) (E := E + 1) N hN hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC (by linarith) hη.2.2 hψ.2.2.1
    hψ.2.2.2.1 hψ.2.2.2.2 hB₀' hδ0 hδ1
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) N hθ₂ (by linarith) hθζ hk
  refine ⟨1, one_pos, max X₀ x₁, le_trans hx₁3 (le_max_right _ _), ?_⟩
  intro x hx A₀ lam hF M₁ M₂ a b c₂ d₂ Y D hMR hMa hb hMc hd α β hα hβ h hh J pairT pairA
  obtain ⟨hxpos, _h20', hNL, hθζL, _hkL⟩ := hx₁ x (le_trans (le_max_right _ _) hx)
  obtain ⟨h20, hθL, hNX, hc⟩ := hcore x (le_trans (le_max_left _ _) hx)
  obtain ⟨hM₁, hM₂, hX34, _hX1, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  by_cases hab : a ≤ b ∧ c₂ ≤ d₂
  swap
  · have hf0 : ∀ u, fD x ζ a b c₂ d₂ α β u = 0 := by
      intro u
      unfold fD
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hab
      obtain ⟨h1', -⟩ := Finset.mem_filter.1 h1
      obtain ⟨h11, h12⟩ := Finset.mem_Ioc.1 h1'
      obtain ⟨h21, h22⟩ := Finset.mem_Ioc.1 h2
      exact ⟨by omega, by omega⟩
    have hT0 : pairT = 0 := by
      simp only [pairT, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    have hA0 : pairA = 0 := by
      simp only [pairA, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    rw [hT0, hA0, sub_zero, norm_zero]
    have : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by positivity
    linarith
  obtain ⟨hab', hcd⟩ := hab
  obtain ⟨hMH, hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  have hBd : x ≤ ((Nat.floor (5 * x) + N.natAbs : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    push_cast
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have hx3 : 3 ≤ x := le_trans hx₁3 (le_trans (le_max_right _ _) hx)
    linarith
  have hB0 : 0 < B0parT70 δ C E ζ ζβ ι ϱ k := by linarith
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B0parT70 δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNl1 : (N.natAbs : ℝ) < Real.exp (lam 1) := by linarith
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ markSet x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcThm26.BadB.Sh.inInt_iff_mark_s hj _ hxpos hN
    · have h1 : lam 1 ≤ lam (j + 1) := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
      have := Real.exp_le_exp.2 h1
      linarith
    · have h1 := hMH.le_K (Finset.mem_range.2 hj)
      rw [KcThm26.BadB.LamExt_lt hj] at h1
      exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hA' := fun a => (KcThm26.BadB.Sh.inA_iff_old_s hdisj hP' a).symm
  have hV := (KcThm26.BadB.Sh.Vmass_eq_s hP').symm
  have hPC := fun m c => (KcThm26.BadB.Sh.prodCard_iff_s (x := x) (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP' j hj p).1 hp
      · intro hp; exact ⟨(HA.mem_markSet.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (KcThm26.BadB.Sh.good_iff_s hP' A Y D c r).symm
  dsimp only at hG
  have hz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h2 : L ≤ (L ^ ζ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (ζ * ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
    have h0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLpos.le ζ
    have h3 := Real.quadratic_le_exp_of_nonneg h0
    linarith
  have hIM : (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs) =
      (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) := by
    apply Finset.filter_congr
    intro m _
    constructor
    · exact fun h => h.1
    · intro hm
      refine ⟨hm, ?_⟩
      rcases hm with rfl | hm
      · exact Nat.coprime_one_left _
      · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        by_contra hg
        have hpf := Nat.minFac_dvd (Nat.gcd N.natAbs m)
        have hp := Nat.minFac_prime hg
        have h1 : (Nat.gcd N.natAbs m).minFac ∣ m := hpf.trans (Nat.gcd_dvd_right _ _)
        have h2 : (Nat.gcd N.natAbs m).minFac ∣ N.natAbs := hpf.trans (Nat.gcd_dvd_left _ _)
        have h3 : m.minFac ≤ (Nat.gcd N.natAbs m).minFac := Nat.minFac_le_of_dvd hp.two_le h1
        have h4 : (Nat.gcd N.natAbs m).minFac ≤ N.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) h2
        have h5 : (m.minFac : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h3.trans h4
        linarith
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hx34 : (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : (N.natAbs : ℝ) + 1 ≤ Real.exp ((N.natAbs : ℝ)) := Real.add_one_le_exp _
      have h2 : Real.exp ((N.natAbs : ℝ)) ≤ x ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
        try rw [← hLdef]
        linarith
      linarith
    have h0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h5 : (M₁ : ℝ) * (M₂ : ℝ) ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hY1r h0
      linarith
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := hx34
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
      _ ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := h5
      _ = (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by ring
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
            a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAYne
    refine ⟨a₀, ?_⟩
    unfold AY at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have key := hc (Nat.floor (5 * x) + N.natAbs) hBd (KcThm26.BadB.LamExt k lam)
    (Finset.range k) (lam 1) _ hMH hF.1 hK M₁ M₂ a b c₂ d₂ Y D hM₁ hM₂ hMa hab' hb hMc hcd hd
    hY1 hNYM hAY' hD1 hDhi α β hα hβ h hh
  dsimp only at key
  simp only [hA', hV, hPC] at key
  rw [hIM] at key
  have hAYeq : AY x N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun y => InA x N k lam y) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hfin : ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := by
    simp only [pairT, pairA, J, KT, KA, fD, stateSet, kappaJ, Hmin, minorArcs, majorArcs,
      boxD, inFiber, rFib, goodState, isProdCard, isProdOn, distInt, Jpar]
    convert key using 30
    all_goals first
      | exact Iff.rfl
      | exact hAYeq
      | (rw [hAYeq]; exact Iff.symm (hG _ Y D _ _))
      | (simp only [hAYeq]; exact Iff.symm (hG _ Y D _ _))
  calc ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := hfin
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
end KcShiftTII.C2Bad

end

section

namespace KcShiftMTS
open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree grid_transfer combine_bound kappa_bounds)
variable (P : Prm)
end KcShiftMTS
open KcShiftTII in

theorem KcShiftTII.minTransferShiftT70 : KcShiftTII.MinTransferShiftStmtT70 := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hPar η ψ hη hψ N hN0
  obtain ⟨hθ0, hθ1, -, -, -, hι, hϱι, hϱ1, hδ0, hδ1, hC, hE, -, hF, hk, hιk⟩ := hPar
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftMTS.main_def θ₂ ι ϱ δ k (Fpar C E ζ ζβ) N hθ0 hθ1 hι
    hϱι hϱ1 hδ0 hk hF
  set L₂ : ℝ := max L₁ (4 * ((N.natAbs : ℝ) + 1)) with hL₂
  refine ⟨15 + Cm, by positivity, max 3 (Real.exp L₂), le_max_left _ _, ?_⟩
  intro x hx A₀ Eacc lam hfam M₁ M₂ Y D hMR h hh J R Msup hMs0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : L₂ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact (le_max_right _ _).trans hx
  have hL1 : L₁ ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hLN : 4 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := (le_max_right _ _).trans hlogx
  have hlog1 : 1 ≤ Real.log x := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hA0 : 0 < A₀ := by
    show 0 < A0par C E ζ ζβ ι ϱ k
    unfold A0par tpar
    linarith
  have hB0 : 2 ≤ B0parT70 δ C E ζ ζβ ι ϱ k := by
    unfold B0parT70
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    have : 0 < A0par C E ζ ζβ ι ϱ k := hA0
    nlinarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 2 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  have hNmark : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have h1 : Real.log (Real.log x) ≤ lam 1 := by linarith
    have h2 : Real.log x ≤ Real.exp (lam 1) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < Real.log x)]
      exact Real.exp_le_exp.mpr h1
    linarith
  obtain ⟨hM1, hM2, hX34, -, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have e : x ^ (3 / 4 : ℝ) = Real.exp (Real.log x * (3 / 4)) := Real.rpow_def_of_pos hxpos _
    have h1 := Real.add_one_le_exp (Real.log x * (3 / 4))
    rw [← e] at h1
    linarith
  set P : KcShiftMTS.Prm := ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftMTS.Hyp P :=
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNmark, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl rfl hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftMTS.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftMTS.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (R : ℝ)) * Eacc) :=
    Real.rpow_nonneg (by linarith) _
  have key : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc)) := by
    have h1 := norm_sub_norm_le (KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) *
      (P.N₀ : ℝ)) : ℂ)) (KcShiftMTS.avgM P)
    have hT' : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        KcShiftMTS.avgM P‖ ≤ Cm * Real.log x ^ (-(2 * (R : ℝ)) * Eacc) := hT
    nlinarith
  rw [← KcShiftMTS.T_R_eq P] at key
  exact key

end
