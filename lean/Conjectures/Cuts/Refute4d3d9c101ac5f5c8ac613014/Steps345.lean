import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterHelpers
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps12
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Step2

namespace RefuteHowardQuarter

open Finset Filter Topology

/-- Iteration 3 (Appendix A.3): piStep2 b hb -> piStep3 b hb. -/
theorem step3_eventually_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) γ := by
  let π := piStep2 b hb
  let κ := leastZero b hb
  let b' := bitSucc b hb
  have hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hs_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.s i) γ =
        (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
    intro i γ h0 h1
    apply vScale_s_step hd pf π i h0 h1
    cases hbi' : b' i with
    | false => exact Or.inl hbi'
    | true => exact Or.inr ⟨hbi', hbi', hbi', hbi', rfl, rfl⟩
  have hsb_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
    intro i γ h0 h1
    apply vScale_sb_step hd pf π i h0 h1
    cases hbi : b i with
    | false => exact Or.inl hbi
    | true => exact Or.inr ⟨hbi, hbi, rfl, rfl, rfl⟩
  obtain ⟨hsbd_lim, hsb_lim⟩ := tendsto_vScale_sb_cycle hd pf π b hsb_step
  have hnextSb_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i; unfold nextSb; split_ifs with h
    · exact hsb_lim ⟨i.1 + 1, h⟩
    · exact hsbd_lim
  have hsd_diff : Tendsto (fun γ => vScale hd pf π .sd γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    have haff := tendsto_sub_of_affine (m := pathUnit d)
      ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4) (hsb_lim ⟨0, by omega⟩)
    refine haff.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    have ed := vScale_eq_qScale hd pf π .sd h0 h1
    change vScale hd pf π .sd γ = qScale hd pf π .sd false γ at ed
    rw [qScale_eq] at ed
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at ed
    rw [ed, div_scaleDen_sd_false hd pf h0]
  have hsd_lim : Tendsto (vScale hd pf π .sd) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b + 4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    have h1 := hsd_diff.add (hsb_lim ⟨0, by omega⟩)
    rw [add_comm] at h1
    exact h1.congr' (Eventually.of_forall (fun γ => by ring))
  have hs_diff : ∀ i : Fin d,
      Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    intro i
    have hsum0 : Tendsto (fun γ =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
          if b' j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1), (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_finset_sum_real _ _ _ (fun j _ => ?_)
      cases hbj : b' j with
      | false => simpa using tendsto_const_nhds
      | true => simpa using (tendsto_pow_one_left _).mul (tendsto_rTerm_zero hd pf j)
    have hcomb : Tendsto (fun γ =>
        (∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
          if b' j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0) +
        γ ^ (6 * (d - i.1) * pathUnit d) * (vScale hd pf π .sd γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
        (γ ^ (6 * (d - i.1) * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * (4 * fLim hd pf ⟨d - 1, by omega⟩) + (1 - 1) * encCycleLim hd pf b)) :=
      (hsum0.add ((tendsto_pow_one_left _).mul hsd_diff)).add
        (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
    have hv : 0 + 1 * (4 * fLim hd pf ⟨d - 1, by omega⟩) + (1 - 1) * encCycleLim hd pf b =
        4 * fLim hd pf ⟨d - 1, by omega⟩ := by ring
    rw [hv] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    have hc := vScale_s_chain hd pf π b' h0 h1 (fun j => hs_step j h0 h1) i.1 (by omega)
    simp only [i.2, dite_true, Fin.eta] at hc
    rw [hc]; ring
  have hnextS_diff : ∀ i : Fin d,
      Tendsto (fun γ => vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    intro i; unfold nextS; split_ifs with h
    · exact hs_diff ⟨i.1 + 1, h⟩
    · exact hsd_diff
  have hs1_diff : ∀ i : Fin d,
      Tendsto (fun γ => vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    intro i
    have hcomb : Tendsto (fun γ =>
        (if b' i then γ ^ (3 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (5 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
        (γ ^ (5 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * (4 * fLim hd pf ⟨d - 1, by omega⟩) + (1 - 1) * encCycleLim hd pf b)) := by
      have hterm0 : Tendsto (fun γ => if b' i then γ ^ (3 * pathUnit d) * rTerm hd pf i γ else 0)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        cases hbi' : b' i with
        | false => simpa using tendsto_const_nhds
        | true => simpa using (tendsto_pow_one_left _).mul (tendsto_rTerm_zero hd pf i)
      exact (hterm0.add ((tendsto_pow_one_left _).mul (hnextS_diff i))).add
        (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
    have hv : 0 + 1 * (4 * fLim hd pf ⟨d - 1, by omega⟩) + (1 - 1) * encCycleLim hd pf b =
        4 * fLim hd pf ⟨d - 1, by omega⟩ := by ring
    rw [hv] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    cases hbi' : b' i with
    | false =>
      have e1 := vScale_eq_qScale hd pf π (.s1 i) h0 h1
      have hs1f : π (.s1 i) = false := hbi'
      rw [hs1f, qScale_eq] at e1
      have hz1 : blockDiscRew hd pf (.s1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true] at e1
      rw [e1]; simp; ring
    | true =>
      have e1 := vScale_eq_qScale hd pf π (.s1 i) h0 h1
      have e2 := vScale_eq_qScale hd pf π (.s2 i) h0 h1
      have e3 := vScale_eq_qScale hd pf π (.s3 i) h0 h1
      have e4 := vScale_eq_qScale hd pf π (.s4 i) h0 h1
      have e5 := vScale_eq_qScale hd pf π (.s5 i) h0 h1
      have h1t : π (.s1 i) = true := hbi'
      have h2t : π (.s2 i) = true := hbi'
      have h3t : π (.s3 i) = true := hbi'
      rw [h1t, qScale_eq] at e1; rw [h2t, qScale_eq] at e2; rw [h3t, qScale_eq] at e3
      change vScale hd pf π (.s4 i) γ = qScale hd pf π (.s4 i) false γ at e4
      change vScale hd pf π (.s5 i) γ = qScale hd pf π (.s5 i) false γ at e5
      rw [qScale_eq] at e4 e5
      have hz1 : blockDiscRew hd pf (.s1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hz2 : blockDiscRew hd pf (.s2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hz3 : blockDiscRew hd pf (.s3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction,
        hasTwoActions, blockTarget, ite_true, one_mul] at e1 e2 e3 e4 e5
      rw [e1, e2, e3, e4, e5]
      have hR := div_scaleDen_s4_false hd pf i h0
      rw [add_div, mul_div_assoc] at hR
      have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hp5 : γ ^ (5 * pathUnit d) =
          γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d))) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      simp only [ite_true]
      rw [← hR, hp3, hp5]; ring
  unfold coreUpdateOK
  rw [Filter.eventually_all]
  intro u
  cases u with
  | s i =>
    cases hbi' : b' i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.2 hbi'
      simpa [π, piStep2, piStep3, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.1 hbi' hbi' hbi'
      simpa [piStep3, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s1 i =>
    cases hbi' : b' i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.1 hbi'
      simpa [π, piStep2, piStep3, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.1 hbi' hbi'
      simpa [piStep3, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s2 i =>
    cases hbi' : b' i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.1 hbi'
      simpa [π, piStep2, piStep3, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.1 hbi'
      simpa [piStep3, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s4 i =>
    obtain ⟨Lc, hLc_lim, _, hLc_le, _, _⟩ := tendsto_vScale_sc_sub_sb0 hd pf π hS3 (hsb_lim ⟨0, by omega⟩) i.1 i.2
    simp only [Fin.eta] at hLc_lim
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (Lc - 4 * fLim hd pf ⟨d - 1, by omega⟩ + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ (2 * pathUnit d) * ((vScale hd pf π (.sc i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) +
          fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * (Lc - 4 * fLim hd pf ⟨d - 1, by omega⟩) + fLim hd pf i -
            4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0)) :=
        (((((tendsto_pow_one_left _).mul (hLc_lim.sub (hnextS_diff i))).add (tendsto_fRat hd pf i)).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub tendsto_const_nhds).sub
          (tendsto_rTerm_zero hd pf i)
      have hv : 1 * (Lc - 4 * fLim hd pf ⟨d - 1, by omega⟩) + fLim hd pf i -
          4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0 =
          Lc - 4 * fLim hd pf ⟨d - 1, by omega⟩ + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      rw [deltaScale_s4_when_s5_false hd pf π i h0 h1 (ne_of_gt hF0) rfl]; ring
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | s5 i =>
    have hsz := tendsto_vScale_sz_sub_sb0 hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    have hsame : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false) =
        Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) := by ext j; simp [π, piStep2]
    rw [hsame] at hsz
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s5 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) -
          4 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i - 1 / 4)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * ((vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) -
          fRat hd pf i γ - 1 / 4)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) -
            4 * fLim hd pf ⟨d - 1, by omega⟩) - fLim hd pf i - 1 / 4)) :=
        (((tendsto_pow_one_left _).mul (hsz.sub (hnextS_diff i))).sub (tendsto_fRat hd pf i)).sub tendsto_const_nhds
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      rw [deltaScale_s5_eq hd pf π i h0 (ne_of_gt hF0)]; ring
    have hsum := sum_fLim_le hd pf i
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sb i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.2 hbi
      simpa [π, piStep2, piStep3, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.1 hbi rfl rfl
      simpa [piStep3, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb1 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.1 rfl rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb2 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.1 rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb4 i =>
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (hs_diff i) (hs1_diff i) (hnextS_diff i) le_rfl le_rfl le_rfl).1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sd =>
    -- Exact identity eq. A.22: delta (sd) = (1 - γ^((6d+1)L)) * (γ^L * encCycleSum b' - vScale sd)
    have hgap_lim : Tendsto (fun γ => γ ^ pathUnit d * encCycleSum hd pf b' γ - vScale hd pf π .sd γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b' - (encCycleLim hd pf b + 4 * fLim hd pf ⟨d - 1, by omega⟩))) := by
      simpa using ((tendsto_pow_one_left _).mul (tendsto_encCycleSum hd pf b')).sub hsd_lim
    have hgap_pos : 0 < encCycleLim hd pf b' - (encCycleLim hd pf b + 4 * fLim hd pf ⟨d - 1, by omega⟩) := by
      have h1 := encCycleLim_bitSucc_sub hd pf b hb
      have h2 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
      linarith
    filter_upwards [eventually_in_Ioo, eventually_pos_of_tendsto_pos hgap_lim hgap_pos] with γ ⟨h0, h1⟩ hgap
    have hchain := vScale_s_chain hd pf π b' h0 h1 (fun j => hs_step j h0 h1) 0 (by omega)
    have hdpos : 0 < d := by omega
    simp only [hdpos, dite_true, Nat.zero_le, Finset.filter_true, Nat.sub_zero] at hchain
    have hden_pos : 0 < 1 - γ ^ ((6 * d + 1) * pathUnit d) := by
      have : γ ^ ((6 * d + 1) * pathUnit d) < 1 :=
        pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; positivity)
      linarith
    have hsum_eq : (∑ i : Fin d, if b' i then γ ^ ((6 * i.1 + 4) * pathUnit d) * rTerm hd pf i γ else 0) =
        (1 - γ ^ ((6 * d + 1) * pathUnit d)) * encCycleSum hd pf b' γ := by
      unfold encCycleSum; field_simp [ne_of_gt hden_pos]
    have hdel : deltaScale hd pf π .sd γ =
        (1 - γ ^ ((6 * d + 1) * pathUnit d)) * (γ ^ pathUnit d * encCycleSum hd pf b' γ - vScale hd pf π .sd γ) := by
      have ed := vScale_eq_qScale hd pf π .sd h0 h1
      change vScale hd pf π .sd γ = qScale hd pf π .sd false γ at ed
      unfold deltaScale
      rw [← ed, qScale_eq]
      have hz1 : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [hchain, hsum_eq]
      have hexp : γ ^ pathUnit d * γ ^ (6 * d * pathUnit d) = γ ^ ((6 * d + 1) * pathUnit d) := by
        rw [← pow_add]; congr 1; ring
      calc γ ^ pathUnit d * ((1 - γ ^ ((6 * d + 1) * pathUnit d)) * encCycleSum hd pf b' γ +
              γ ^ (6 * d * pathUnit d) * vScale hd pf π .sd γ) - vScale hd pf π .sd γ
          = (1 - γ ^ ((6 * d + 1) * pathUnit d)) * (γ ^ pathUnit d * encCycleSum hd pf b' γ) +
              (γ ^ pathUnit d * γ ^ (6 * d * pathUnit d) - 1) * vScale hd pf π .sd γ := by ring
        _ = (1 - γ ^ ((6 * d + 1) * pathUnit d)) * (γ ^ pathUnit d * encCycleSum hd pf b' γ - vScale hd pf π .sd γ) := by
              rw [hexp]; ring
    exact coreUpdateAt_of_pos (by rw [hdel]; exact mul_pos hden_pos hgap)
  | sbd =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .sbd γ rfl)
  | sc i =>
    have hsc := eventually_deltaScale_sc_of_S3_false hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    filter_upwards [hsc] with γ hγ
    by_cases hle : i.1 ≤ κ.1 + 2
    · have hall : ∀ j : Fin d, j.1 < i.1 → π (.sc j) = true := fun j hj => by
        simp only [π, piStep2, decide_eq_true_eq]; omega
      split_ifs at hγ
      have hpi : piStep3 b hb (.sc i) = true := by simp [piStep3, κ, hle]
      rw [hpi]; exact coreUpdateAt_of_pos hγ
    · have hnot : ¬ (∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) := by
        intro hall
        have := hall ⟨κ.1 + 2, by omega⟩ (by dsimp; omega)
        simp only [π, piStep2, decide_eq_true_eq] at this; omega
      split_ifs at hγ
      have hpi : piStep3 b hb (.sc i) = false := by simp [piStep3, κ, hle]
      rw [hpi]; exact coreUpdateAt_of_neg hγ
  | sz i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf i,
      eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hFi hF0
    have hdel := deltaScale_sz_of_S3_false hd pf π i h0 h1 hS3
    have hfpos : 0 < fRat hd pf i γ := div_pos hFi hF0
    have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
    exact coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | scm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .scm1 γ rfl)
  | szm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .szm1 γ rfl)
  | sr0 i =>
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (hs_diff i) (hs1_diff i) (hnextS_diff i) le_rfl le_rfl le_rfl).2.1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr1 i =>
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (hs_diff i) (hs1_diff i) (hnextS_diff i) le_rfl le_rfl le_rfl).2.2.1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr2 i =>
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (hs_diff i) (hs1_diff i) (hnextS_diff i) le_rfl le_rfl le_rfl).2.2.2] with γ hγ
    exact coreUpdateAt_of_neg hγ

/-- Iteration 4 (Appendix A.4): piStep3 b hb -> piStep4 b hb. -/
theorem step4_eventually_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) γ := by
  let π := piStep3 b hb
  let κ := leastZero b hb
  let b' := bitSucc b hb
  have hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hs_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.s i) γ =
        (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
    intro i γ h0 h1
    apply vScale_s_step hd pf π i h0 h1
    cases hbi' : b' i with
    | false => exact Or.inl hbi'
    | true => exact Or.inr ⟨hbi', hbi', hbi', rfl, rfl, rfl⟩
  have hsb_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
    intro i γ h0 h1
    apply vScale_sb_step hd pf π i h0 h1
    cases hbi : b i with
    | false => exact Or.inl hbi
    | true => exact Or.inr ⟨hbi, rfl, rfl, rfl, rfl⟩
  obtain ⟨hsd_lim, hs_lim⟩ := tendsto_vScale_s_cycle hd pf π b' rfl hs_step
  obtain ⟨hsbd_lim, hsb_lim⟩ := tendsto_vScale_sb_cycle hd pf π b hsb_step
  have hnextS_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextS i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b')) := by
    intro i; unfold nextS; split_ifs with h
    · exact hs_lim ⟨i.1 + 1, h⟩
    · exact hsd_lim
  have hnextSb_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i; unfold nextSb; split_ifs with h
    · exact hsb_lim ⟨i.1 + 1, h⟩
    · exact hsbd_lim
  have hs1_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (.s1 i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b')) := by
    intro i
    have hterm0 : Tendsto (fun γ => if b' i then γ ^ (3 * pathUnit d) * rTerm hd pf i γ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      cases hbi' : b' i with
      | false => simpa using tendsto_const_nhds
      | true => simpa using (tendsto_pow_one_left _).mul (tendsto_rTerm_zero hd pf i)
    have hcomb : Tendsto (fun γ =>
        (if b' i then γ ^ (3 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (5 * pathUnit d) * vScale hd pf π (nextS i) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * encCycleLim hd pf b')) :=
      hterm0.add ((tendsto_pow_one_left _).mul (hnextS_lim i))
    rw [zero_add, one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    cases hbi' : b' i with
    | false =>
      have e1 := vScale_eq_qScale hd pf π (.s1 i) h0 h1
      have hs1f : π (.s1 i) = false := hbi'
      rw [hs1f, qScale_eq] at e1
      have hz1 : blockDiscRew hd pf (.s1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true] at e1
      rw [e1]; simp
    | true =>
      have e1 := vScale_eq_qScale hd pf π (.s1 i) h0 h1
      have e2 := vScale_eq_qScale hd pf π (.s2 i) h0 h1
      have e3 := vScale_eq_qScale hd pf π (.s3 i) h0 h1
      have e4 := vScale_eq_qScale hd pf π (.s4 i) h0 h1
      have e5 := vScale_eq_qScale hd pf π (.s5 i) h0 h1
      have h1t : π (.s1 i) = true := hbi'
      have h2t : π (.s2 i) = true := hbi'
      rw [h1t, qScale_eq] at e1; rw [h2t, qScale_eq] at e2
      change vScale hd pf π (.s3 i) γ = qScale hd pf π (.s3 i) true γ at e3
      change vScale hd pf π (.s4 i) γ = qScale hd pf π (.s4 i) false γ at e4
      change vScale hd pf π (.s5 i) γ = qScale hd pf π (.s5 i) false γ at e5
      rw [qScale_eq] at e3 e4 e5
      have hz1 : blockDiscRew hd pf (.s1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hz2 : blockDiscRew hd pf (.s2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hz3 : blockDiscRew hd pf (.s3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction,
        hasTwoActions, blockTarget, ite_true, one_mul] at e1 e2 e3 e4 e5
      rw [e1, e2, e3, e4, e5]
      have hR := div_scaleDen_s4_false hd pf i h0
      rw [add_div, mul_div_assoc] at hR
      have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hp5 : γ ^ (5 * pathUnit d) =
          γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d))) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      simp only [ite_true]
      rw [← hR, hp3, hp5]; ring
  have hgap : 16 * fLim hd pf ⟨d - 1, by omega⟩ ≤ encCycleLim hd pf b' - encCycleLim hd pf b :=
    encCycleLim_bitSucc_sub hd pf b hb
  unfold coreUpdateOK
  rw [Filter.eventually_all]
  intro u
  cases u with
  | s i =>
    cases hbi' : b' i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.2 hbi'
      simpa [π, piStep3, piStep4, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.1 hbi' hbi' rfl
      simpa [piStep4, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s1 i =>
    cases hbi' : b' i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.1 hbi'
      simpa [π, piStep3, piStep4, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.1 hbi' rfl
      simpa [piStep4, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s2 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.1 rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s4 i =>
    obtain ⟨Lc, hLc_lim, _, hLc_le, _, _⟩ := tendsto_vScale_sc_sub_sb0 hd pf π hS3 (hsb_lim ⟨0, by omega⟩) i.1 i.2
    simp only [Fin.eta] at hLc_lim
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (Lc - (encCycleLim hd pf b' - encCycleLim hd pf b) + fLim hd pf i -
          4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ (2 * pathUnit d) * ((vScale hd pf π (.sc i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) +
          fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * (Lc - (encCycleLim hd pf b' - encCycleLim hd pf b)) + fLim hd pf i -
            4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0)) :=
        (((((tendsto_pow_one_left _).mul (hLc_lim.sub ((hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩)))).add
          (tendsto_fRat hd pf i)).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub tendsto_const_nhds).sub
          (tendsto_rTerm_zero hd pf i)
      have hv : 1 * (Lc - (encCycleLim hd pf b' - encCycleLim hd pf b)) + fLim hd pf i -
          4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0 =
          Lc - (encCycleLim hd pf b' - encCycleLim hd pf b) + fLim hd pf i -
          4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      rw [deltaScale_s4_when_s5_false hd pf π i h0 h1 (ne_of_gt hF0) rfl]; ring
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | s5 i =>
    have hsz := tendsto_vScale_sz_sub_sb0 hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    have hsame : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false) =
        Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) := by ext j; simp [π, piStep3]
    rw [hsame] at hsz
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s5 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) -
          (encCycleLim hd pf b' - encCycleLim hd pf b) - fLim hd pf i - 1 / 4)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * ((vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) -
          fRat hd pf i γ - 1 / 4)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) -
            (encCycleLim hd pf b' - encCycleLim hd pf b)) - fLim hd pf i - 1 / 4)) :=
        (((tendsto_pow_one_left _).mul (hsz.sub ((hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩)))).sub
          (tendsto_fRat hd pf i)).sub tendsto_const_nhds
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      rw [deltaScale_s5_eq hd pf π i h0 (ne_of_gt hF0)]; ring
    have hsum := sum_fLim_le hd pf i
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sb i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.1 rfl rfl rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb1 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.1 rfl rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb2 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.1 rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb4 i =>
    obtain ⟨hb4, _, _, _⟩ := tendsto_S3_sb4_a0_bounds hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sb4 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ + (encCycleLim hd pf b' - encCycleLim hd pf b))) := by
      have hcomb : Tendsto (fun γ => -8 * fRat hd pf ⟨d - 1, by omega⟩ γ +
          γ ^ pathUnit d * vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * encCycleLim hd pf b' - encCycleLim hd pf b)) :=
        (((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).add
          ((tendsto_pow_one_left _).mul (hs_lim i))).sub (hsb_lim ⟨0, by omega⟩)
      have hv : -8 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * encCycleLim hd pf b' - encCycleLim hd pf b =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ + (encCycleLim hd pf b' - encCycleLim hd pf b) := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sb4_true hd pf i h0]
    have hdiff : Tendsto (deltaScale hd pf π (.sb4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ + (encCycleLim hd pf b' - encCycleLim hd pf b)) - 0)) :=
      (hq1.sub hb4).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_pos_of_tendsto_pos hdiff (by linarith)] with γ hγ
    exact coreUpdateAt_of_pos hγ
  | sd =>
    have hdiff_lim : Tendsto (deltaScale hd pf π .sd) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - encCycleLim hd pf b - 4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.s ⟨0, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
          4 * fRat hd pf ⟨d - 1, by omega⟩ γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (1 * (encCycleLim hd pf b' - encCycleLim hd pf b) - 4 * fLim hd pf ⟨d - 1, by omega⟩)) :=
        ((tendsto_pow_one_left _).mul ((hs_lim ⟨0, by omega⟩).sub (hsb_lim ⟨0, by omega⟩))).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      unfold deltaScale; rw [qScale_eq, qScale_eq]
      have hz1 : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sd_false hd pf h0]; ring
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_pos_of_tendsto_pos hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_pos hγ
  | sbd =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .sbd γ rfl)
  | sc i =>
    have hsc := eventually_deltaScale_sc_of_S3_false hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    filter_upwards [hsc] with γ hγ
    by_cases hle : i.1 ≤ κ.1 + 3
    · have hall : ∀ j : Fin d, j.1 < i.1 → π (.sc j) = true := fun j hj => by
        simp only [π, piStep3, decide_eq_true_eq]; omega
      split_ifs at hγ
      have hpi : piStep4 b hb (.sc i) = true := by simp [piStep4, κ, hle]
      rw [hpi]; exact coreUpdateAt_of_pos hγ
    · have hnot : ¬ (∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) := by
        intro hall
        have := hall ⟨κ.1 + 3, by omega⟩ (by dsimp; omega)
        simp only [π, piStep3, decide_eq_true_eq] at this; omega
      split_ifs at hγ
      have hpi : piStep4 b hb (.sc i) = false := by simp [piStep4, κ, hle]
      rw [hpi]; exact coreUpdateAt_of_neg hγ
  | sz i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf i,
      eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hFi hF0
    have hdel := deltaScale_sz_of_S3_false hd pf π i h0 h1 hS3
    have hfpos : 0 < fRat hd pf i γ := div_pos hFi hF0
    have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
    exact coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | scm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .scm1 γ rfl)
  | szm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .szm1 γ rfl)
  | sr0 i =>
    obtain ⟨_, ⟨L0, hL0, _, hL0_le⟩, _, _⟩ := tendsto_S3_sb4_a0_bounds hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr0 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b))) := by
      have h1sub : Tendsto (fun γ : ℝ => 1 - γ ^ pathUnit d) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_one_left (pathUnit d))
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ + (1 - γ ^ pathUnit d)) +
          γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b)) :=
        (((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add h1sub).add
          ((tendsto_pow_one_left _).mul (hnextS_lim i))).sub (hsb_lim ⟨0, by omega⟩)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b) := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true]
      rw [div_scaleDen_sr0_true hd pf i h0 (ne_of_gt hF0)]
    have hdiff : Tendsto (deltaScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b)) - L0)) :=
      (hq1.sub hL0).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_pos_of_tendsto_pos hdiff (by linarith)] with γ hγ
    exact coreUpdateAt_of_pos hγ
  | sr1 i =>
    obtain ⟨_, _, ⟨L1, hL1, _, hL1_le⟩, _⟩ := tendsto_S3_sb4_a0_bounds hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr1 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b))) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ) +
          γ ^ pathUnit d * vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b)) :=
        ((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add
          ((tendsto_pow_one_left _).mul (hs1_lim i))).sub (hsb_lim ⟨0, by omega⟩)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b) := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sr1_true hd pf i h0]
    have hdiff : Tendsto (deltaScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b)) - L1)) :=
      (hq1.sub hL1).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_pos_of_tendsto_pos hdiff (by linarith)] with γ hγ
    exact coreUpdateAt_of_pos hγ
  | sr2 i =>
    obtain ⟨_, _, _, ⟨L2, hL2, _, hL2_le⟩⟩ := tendsto_S3_sb4_a0_bounds hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr2 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b))) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ) +
          γ ^ pathUnit d * vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b)) :=
        ((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add
          ((tendsto_pow_one_left _).mul (hs1_lim i))).sub (hsb_lim ⟨0, by omega⟩)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * encCycleLim hd pf b' - encCycleLim hd pf b =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b) := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sr2_true hd pf i h0]
    have hdiff : Tendsto (deltaScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + (encCycleLim hd pf b' - encCycleLim hd pf b)) - L2)) :=
      (hq1.sub hL2).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_pos_of_tendsto_pos hdiff (by linarith)] with γ hγ
    exact coreUpdateAt_of_pos hγ

end RefuteHowardQuarter
