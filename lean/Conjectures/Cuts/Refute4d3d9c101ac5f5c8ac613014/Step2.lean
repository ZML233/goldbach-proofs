import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterHelpers
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps12

namespace RefuteHowardQuarter

open Finset Filter Topology

/-- Helper eq. A.16: when s1=s2=s3=true, delta at s, s1, s2, s3 are positive multiples of
    vScale (s4 i) - γ^(2L) * vScale (nextS i). -/
lemma deltaScale_s_all_one {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hs1 : π (.s1 i) = true) (hs2 : π (.s2 i) = true) (hs3 : π (.s3 i) = true) :
    let D := vScale hd pf π (.s4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ
    deltaScale hd pf π (.s3 i) γ = γ ^ pathUnit d * D ∧
    deltaScale hd pf π (.s2 i) γ = γ ^ (2 * pathUnit d) * D ∧
    deltaScale hd pf π (.s1 i) γ = γ ^ (3 * pathUnit d) * D ∧
    deltaScale hd pf π (.s i) γ = γ ^ (4 * pathUnit d) * D ∧
    vScale hd pf π (.s1 i) γ = γ ^ (3 * pathUnit d) * vScale hd pf π (.s4 i) γ ∧
    (π (.s i) = true → vScale hd pf π (.s i) γ = γ ^ (4 * pathUnit d) * vScale hd pf π (.s4 i) γ) := by
  have e1 := vScale_eq_qScale hd pf π (.s1 i) hγ0 hγ1
  have e2 := vScale_eq_qScale hd pf π (.s2 i) hγ0 hγ1
  have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
  rw [hs1, qScale_eq] at e1; rw [hs2, qScale_eq] at e2; rw [hs3, qScale_eq] at e3
  have hzs : ∀ a, blockDiscRew hd pf (.s i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs1 : ∀ a, blockDiscRew hd pf (.s1 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs2 : ∀ a, blockDiscRew hd pf (.s2 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs3 : ∀ a, blockDiscRew hd pf (.s3 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  simp only [hzs1, hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction,
    hasTwoActions, blockTarget, ite_true, one_mul] at e1 e2 e3
  have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
  have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * γ ^ (2 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * γ ^ (3 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp5 : γ ^ (5 * pathUnit d) = γ ^ pathUnit d * γ ^ (4 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp6 : γ ^ (6 * pathUnit d) = γ ^ pathUnit d * γ ^ (5 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, hp3]; ring
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, e3, hp4, hp3, hp2]; ring
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, e2, e3, hp5, hp4, hp3, hp2]; ring
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, e1, e2, e3, hp6, hp5, hp4, hp3, hp2]; ring
  · rw [e1, e2, e3, hp3, hp2]; ring
  · intro hs0
    have e0 := vScale_eq_qScale hd pf π (.s i) hγ0 hγ1
    rw [hs0, qScale_eq] at e0
    simp only [hzs, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e0
    rw [e0, e1, e2, e3, hp4, hp3, hp2]; ring

/-- Scaled reward of s4(false) -> s5(true) -> sz: equals rTerm i - γ^L * (fRat i + 1/4). -/
lemma div_scaleDen_s4_false_s5_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d)
    {γ : ℝ} (hγ0 : 0 < γ) (hF0 : evalPF pf ⟨0, by omega⟩ γ ≠ 0) :
    (blockDiscRew hd pf (.s4 i) false γ + γ ^ pathUnit d * blockDiscRew hd pf (.s5 i) true γ) /
      scaleDen hd pf γ = rTerm hd pf i γ - γ ^ pathUnit d * (fRat hd pf i γ + 1 / 4) := by
  rw [blockDiscRew_s4_false, blockDiscRew_s5_true, rTerm_eq]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0, hF0]
  ring

/-- Iteration 2 (Appendix A.2): piStep1 b hb -> piStep2 b hb (requires bitSucc b hb is not all ones). -/
theorem step2_eventually_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) (hb' : ¬ allOnes (bitSucc b hb)) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) γ := by
  let π := piStep1 b hb
  let κ := leastZero b hb
  let b' := bitSucc b hb
  have hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hsb_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
    intro i γ h0 h1
    apply vScale_sb_step hd pf π i h0 h1
    cases hbi : b i with
    | false => exact Or.inl hbi
    | true => exact Or.inr ⟨hbi, hbi, hbi, rfl, rfl⟩
  obtain ⟨hsbd_lim, hsb_lim⟩ := tendsto_vScale_sb_cycle hd pf π b hsb_step
  have hnextSb_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i; unfold nextSb; split_ifs with h
    · exact hsb_lim ⟨i.1 + 1, h⟩
    · exact hsbd_lim
  -- sz limit (all sz choose false under π)
  have hsz_lim : ∀ i : Fin d,
      Tendsto (fun γ => vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j)) := by
    intro i
    have h1 := tendsto_vScale_sz_sub_sb0 hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    have hsame : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false) =
        Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) := by
      ext j; simp [π, piStep1]
    rw [hsame] at h1
    exact h1
  -- sc limits
  have hsc_lim : ∀ i : Fin d, ∃ Lc : ℝ,
      Tendsto (fun γ => vScale hd pf π (.sc i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 Lc) ∧
      0 ≤ Lc ∧ Lc ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩ ∧
      (i.1 ≤ κ.1 → Lc = 4 * fLim hd pf ⟨d - 1, by omega⟩) := by
    intro i
    obtain ⟨Lc, h1, h2, h3, h4, _⟩ := tendsto_vScale_sc_sub_sb0 hd pf π hS3 (hsb_lim ⟨0, by omega⟩) i.1 i.2
    simp only [Fin.eta] at h1
    refine ⟨Lc, h1, h2, h3, fun hi => h4 (fun j hj => ?_)⟩
    simp only [π, piStep1, decide_eq_true_eq]
    omega
  -- vScale (s4 i) - vScale (sb 0) when b' i = false (eq. A.17)
  have hs4_zero_lim : ∀ i : Fin d, b' i = false →
      ∃ L4 : ℝ,
        Tendsto (fun γ => vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 L4) ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), fLim hd pf j) - 1 / 4 ≤ L4 ∧
        L4 ≤ fLim hd pf i - 1 / 2 := by
    intro i hbi'
    by_cases hilt : i.1 < κ.1
    · -- Case I: i < κ, π(s4 i) = true
      obtain ⟨Lc, hLc_lim, _, _, hLc_eq⟩ := hsc_lim i
      have hLc : Lc = 4 * fLim hd pf ⟨d - 1, by omega⟩ := hLc_eq (le_of_lt hilt)
      refine ⟨fLim hd pf i - 1 / 2, ?_, ?_, le_rfl⟩
      · have hcomb : Tendsto (fun γ =>
            (fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2) +
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2) + 1 * Lc +
              (1 - 1) * encCycleLim hd pf b)) :=
          (((((tendsto_fRat hd pf i).sub ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub
            tendsto_const_nhds).add ((tendsto_pow_one_left _).mul hLc_lim)).add
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩)))
        have hv : (fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2) + 1 * Lc +
            (1 - 1) * encCycleLim hd pf b = fLim hd pf i - 1 / 2 := by rw [hLc]; ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
        have e4 := vScale_eq_qScale hd pf π (.s4 i) h0 h1
        have hs4t : π (.s4 i) = true := by
          simp only [π, piStep1, decide_eq_true_eq]; exact hilt
        rw [hs4t, qScale_eq] at e4
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true] at e4
        have hrw : blockDiscRew hd pf (.s4 i) true γ / scaleDen hd pf γ =
            fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 := by
          rw [blockDiscRew_s4_true]; unfold scaleDen fRat; field_simp [ne_of_gt h0, ne_of_gt hF0]; ring
        rw [e4, hrw]; ring
      · have := sum_fLim_lt hd pf i; linarith
    · -- Case II: i > κ and b i = false, π(s4 i) = false, π(s5 i) = true
      have higt : κ.1 < i.1 ∧ b i = false := by
        have hdef : b' i = (if i.1 < κ.1 then false else if i.1 = κ.1 then true else b i) := rfl
        rw [hdef] at hbi'
        simp only [hilt, ite_false] at hbi'
        by_cases heq : i.1 = κ.1
        · simp [heq] at hbi'
        · simp only [heq, ite_false] at hbi'
          exact ⟨by omega, hbi'⟩
      let L4 : ℝ := (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), fLim hd pf j) - 1 / 4
      refine ⟨L4, ?_, le_rfl, ?_⟩
      · have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j =
            fLim hd pf i + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), fLim hd pf j := by
          have hs : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) =
              insert i (Finset.univ.filter (fun j : Fin d => j.1 < i.1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : i ∉ Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by simp
          rw [hs, Finset.sum_insert hnot]
        have hcomb : Tendsto (fun γ =>
            (rTerm hd pf i γ - γ ^ pathUnit d * (fRat hd pf i γ + 1 / 4)) +
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((0 - 1 * (fLim hd pf i + 1 / 4)) +
              1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) +
              (1 - 1) * encCycleLim hd pf b)) :=
          ((((tendsto_rTerm_zero hd pf i).sub
            ((tendsto_pow_one_left _).mul ((tendsto_fRat hd pf i).add tendsto_const_nhds))).add
            ((tendsto_pow_one_left _).mul (hsz_lim i))).add
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩)))
        have hv : (0 - 1 * (fLim hd pf i + 1 / 4)) +
            1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) +
            (1 - 1) * encCycleLim hd pf b = L4 := by rw [hsplit]; dsimp [L4]; ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
        have e4 := vScale_eq_qScale hd pf π (.s4 i) h0 h1
        have e5 := vScale_eq_qScale hd pf π (.s5 i) h0 h1
        have hs4f : π (.s4 i) = false := by
          simp only [π, piStep1, decide_eq_false_iff_not]; exact hilt
        have hs5t : π (.s5 i) = true := by
          simp only [π, piStep1, decide_eq_true_eq]; exact higt
        rw [hs4f, qScale_eq] at e4; rw [hs5t, qScale_eq] at e5
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at e4 e5
        rw [e4, e5]
        have hR := div_scaleDen_s4_false_s5_true hd pf i h0 (ne_of_gt hF0)
        rw [add_div, mul_div_assoc] at hR
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hp2]; linarith
      · have := sum_fLim_lt hd pf i; dsimp [L4]; linarith
  -- Backward induction from d down to 0 for s_k - sb_0 (proves A.18, A.20, and L_0 for sd!)
  let sOrSd (k : ℕ) : CoreState d := if h : k < d then .s ⟨k, h⟩ else .sd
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
  have hs4f_of_true : ∀ i : Fin d, b' i = true → π (.s4 i) = false := by
    intro i hbi'
    simp only [π, piStep1, decide_eq_false_iff_not]
    intro hilt
    have hdef : b' i = false := by
      have : b' i = (if i.1 < κ.1 then false else if i.1 = κ.1 then true else b i) := rfl
      rw [this]; split_ifs with h1
      · rfl
      · exfalso; exact h1 hilt
    rw [hdef] at hbi'; cases hbi'
  have hs5f_of_true : ∀ i : Fin d, b' i = true → π (.s5 i) = false := by
    intro i hbi'
    simp only [π, piStep1, decide_eq_false_iff_not]
    rintro ⟨higt, hbf⟩
    have h1 : ¬ (i.1 < κ.1) := by omega
    have h2 : i.1 ≠ κ.1 := by omega
    have hdef : b' i = false := by
      have : b' i = (if i.1 < κ.1 then false else if i.1 = κ.1 then true else b i) := rfl
      rw [this]; simp [h1, h2, hbf]
    rw [hdef] at hbi'; cases hbi'
  have hs_back : ∀ k : ℕ, (hk : k ≤ d) →
      ∃ Lk : ℝ,
        Tendsto (fun γ => vScale hd pf π (sOrSd k) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 Lk) ∧
        Lk ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩ ∧
        (∀ hk0 : 0 < k, fLim hd pf ⟨k - 1, by omega⟩ - 1 / 4 ≤ Lk) ∧
        ((∃ j : Fin d, k ≤ j.1 ∧ b' j = false) → Lk ≤ fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2) := by
    intro k hk
    induction hdiff : d - k generalizing k with
    | zero =>
      have hkd : k = d := by omega
      refine ⟨4 * fLim hd pf ⟨d - 1, by omega⟩, ?_, le_rfl, ?_, ?_⟩
      · have hs : sOrSd k = .sd := by simp [sOrSd, hkd]
        rw [hs]; exact hsd_diff
      · intro _
        have hfin : (⟨k - 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith
      · rintro ⟨j, hjge, _⟩; omega
    | succ m ih =>
      have hklt : k < d := by omega
      set i : Fin d := ⟨k, hklt⟩
      obtain ⟨Lnext, hLnext_lim, hLnext_le, hLnext_ge, hLnext_zero⟩ := ih (k + 1) (by omega) (by omega)
      have hnext_eq : nextS i = sOrSd (k + 1) := by
        unfold nextS sOrSd; rfl
      rw [← hnext_eq] at hLnext_lim
      cases hbi' : b' i with
      | false =>
        obtain ⟨L4, hL4_lim, hL4_ge, hL4_le⟩ := hs4_zero_lim i hbi'
        have hs_eq_lim : Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 L4) := by
          have hcomb : Tendsto (fun γ =>
              γ ^ (4 * pathUnit d) * (vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
              (γ ^ (4 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
              (𝓝[<] (1 : ℝ)) (𝓝 (1 * L4 + (1 - 1) * encCycleLim hd pf b)) :=
            ((tendsto_pow_one_left _).mul hL4_lim).add
              (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
          have hv : 1 * L4 + (1 - 1) * encCycleLim hd pf b = L4 := by ring
          rw [hv] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
          have ha := (deltaScale_s_all_one hd pf π i h0 h1 rfl rfl rfl).2.2.2.2.2 rfl
          rw [ha]; ring
        refine ⟨L4, ?_, ?_, ?_, ?_⟩
        · simpa [sOrSd, hklt] using hs_eq_lim
        · have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
          have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
          linarith
        · intro hkpos
          have hmem : (⟨k - 1, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
            simp [i]; omega
          have hsingle := Finset.single_le_sum (f := fun j => fLim hd pf j)
            (fun j _ => by have := fLim_ge_one hd pf j; linarith) hmem
          linarith
        · intro _
          have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
          linarith
      | true =>
        -- b' i = true: s4 i = false, s5 i = false, so vScale (s i) - sb 0 has same limit Lnext!
        have hs4f : π (.s4 i) = false := hs4f_of_true i hbi'
        have hs5f : π (.s5 i) = false := hs5f_of_true i hbi'
        have hs_eq_lim : Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 Lnext) := by
          have hcomb : Tendsto (fun γ =>
              γ ^ (4 * pathUnit d) * rTerm hd pf i γ +
              γ ^ (6 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
              (γ ^ (6 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
              (𝓝[<] (1 : ℝ)) (𝓝 (1 * 0 + 1 * Lnext + (1 - 1) * encCycleLim hd pf b)) :=
            ((((tendsto_pow_one_left _).mul (tendsto_rTerm_zero hd pf i)).add
              ((tendsto_pow_one_left _).mul hLnext_lim)).add
              (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩)))
          have hv : 1 * 0 + 1 * Lnext + (1 - 1) * encCycleLim hd pf b = Lnext := by ring
          rw [hv] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
          have hstep := vScale_s_step hd pf π i h0 h1 (Or.inr ⟨rfl, rfl, rfl, rfl, hs4f, hs5f⟩)
          simp only [π, piStep1, ite_true] at hstep
          rw [hstep]; ring
        refine ⟨Lnext, ?_, hLnext_le, ?_, ?_⟩
        · simpa [sOrSd, hklt] using hs_eq_lim
        · intro hkpos
          have hge_i := hLnext_ge (by omega)
          simp only [Nat.add_sub_cancel] at hge_i
          have hmono := fLim_mono hd pf (i := ⟨k - 1, by omega⟩) (j := ⟨k, by omega⟩) (by dsimp; omega)
          linarith
        · rintro ⟨j, hjge, hjf⟩
          have hjgt : k + 1 ≤ j.1 := by
            by_contra hle
            have : j = i := Fin.ext (by show j.1 = k; omega)
            rw [this, hbi'] at hjf; cases hjf
          exact hLnext_zero ⟨j, hjgt, hjf⟩
  -- Helper extracting limit of vScale (s i) - vScale (sb 0), vScale (s1 i) - vScale (sb 0), vScale (nextS i) - vScale (sb 0)
  have hs_info : ∀ i : Fin d, ∃ Ls Lsn : ℝ,
      Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) (𝓝[<] (1 : ℝ)) (𝓝 Ls) ∧
      Tendsto (fun γ => vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) (𝓝[<] (1 : ℝ)) (𝓝 Ls) ∧
      Tendsto (fun γ => vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) (𝓝[<] (1 : ℝ)) (𝓝 Lsn) ∧
      Ls ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩ ∧
      fLim hd pf i - 1 / 4 ≤ Lsn ∧ Lsn ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩ := by
    intro i
    obtain ⟨Ls, hLs_lim, hLs_le, _, _⟩ := hs_back i.1 (by omega)
    obtain ⟨Lsn, hLsn_lim, hLsn_le, hLsn_ge, _⟩ := hs_back (i.1 + 1) (by omega)
    have hs_lim' : Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 Ls) := by simpa [sOrSd, i.2] using hLs_lim
    have hsn_lim' : Tendsto (fun γ => vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 Lsn) := by
      have : nextS i = sOrSd (i.1 + 1) := rfl
      rw [this]; exact hLsn_lim
    have hs1_lim' : Tendsto (fun γ => vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 Ls) := by
      -- vScale (s i) = γ^L * vScale (s1 i), so vScale (s1 i) = γ^(-L) * vScale (s i)
      have hcomb : Tendsto (fun γ =>
          (vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) / γ ^ pathUnit d +
          (1 / γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (Ls / 1 + (1 / 1 - 1) * encCycleLim hd pf b)) :=
        (hs_lim'.div (tendsto_pow_one_left _) one_ne_zero).add
          (((tendsto_const_nhds.div (tendsto_pow_one_left _) one_ne_zero).sub tendsto_const_nhds).mul
            (hsb_lim ⟨0, by omega⟩))
      have hv : Ls / 1 + (1 / 1 - 1) * encCycleLim hd pf b = Ls := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have e0 := vScale_eq_qScale hd pf π (.s i) h0 h1
      change vScale hd pf π (.s i) γ = qScale hd pf π (.s i) true γ at e0
      rw [qScale_eq] at e0
      have hz0 : blockDiscRew hd pf (.s i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz0, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul] at e0
      have hpow_ne : γ ^ pathUnit d ≠ 0 := pow_ne_zero _ (ne_of_gt h0)
      rw [e0]; field_simp [hpow_ne]; ring
    have hge_i : fLim hd pf i - 1 / 4 ≤ Lsn := by
      have := hLsn_ge (by omega)
      simpa using this
    exact ⟨Ls, Lsn, hs_lim', hs1_lim', hsn_lim', hLs_le, hge_i, hLsn_le⟩
  unfold coreUpdateOK
  rw [Filter.eventually_all]
  intro u
  cases u with
  | s i =>
    cases hbi' : b' i with
    | true =>
      have hs4f : π (.s4 i) = false := hs4f_of_true i hbi'
      have hs5f : π (.s5 i) = false := hs5f_of_true i hbi'
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 hs4f hs5f).2.2.2.2.2.1 rfl rfl rfl
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
    | false =>
      obtain ⟨L4, hL4_lim, _, hL4_le⟩ := hs4_zero_lim i hbi'
      obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
      have hD_lim : Tendsto (fun γ =>
          vScale hd pf π (.s4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (L4 - Lsn)) := by
        have hcomb : Tendsto (fun γ =>
            (vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            γ ^ (2 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b)) :=
          (hL4_lim.sub ((tendsto_pow_one_left _).mul hsn_lim)).sub
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
        have hv : L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b = L4 - Lsn := by ring
        rw [hv] at hcomb
        exact hcomb.congr' (Eventually.of_forall (fun γ => by ring))
      filter_upwards [eventually_in_Ioo, eventually_neg_of_tendsto_neg hD_lim (by linarith)] with γ ⟨h0, h1⟩ hD
      have hdel := (deltaScale_s_all_one hd pf π i h0 h1 rfl rfl rfl).2.2.2.1
      have hpow : 0 < γ ^ (4 * pathUnit d) := pow_pos h0 _
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | s1 i =>
    cases hbi' : b' i with
    | true =>
      have hs4f : π (.s4 i) = false := hs4f_of_true i hbi'
      have hs5f : π (.s5 i) = false := hs5f_of_true i hbi'
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 hs4f hs5f).2.2.2.1 rfl rfl
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
    | false =>
      obtain ⟨L4, hL4_lim, _, hL4_le⟩ := hs4_zero_lim i hbi'
      obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
      have hD_lim : Tendsto (fun γ =>
          vScale hd pf π (.s4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (L4 - Lsn)) := by
        have hcomb : Tendsto (fun γ =>
            (vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            γ ^ (2 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b)) :=
          (hL4_lim.sub ((tendsto_pow_one_left _).mul hsn_lim)).sub
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
        have hv : L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b = L4 - Lsn := by ring
        rw [hv] at hcomb
        exact hcomb.congr' (Eventually.of_forall (fun γ => by ring))
      filter_upwards [eventually_in_Ioo, eventually_neg_of_tendsto_neg hD_lim (by linarith)] with γ ⟨h0, h1⟩ hD
      have hdel := (deltaScale_s_all_one hd pf π i h0 h1 rfl rfl rfl).2.2.1
      have hpow : 0 < γ ^ (3 * pathUnit d) := pow_pos h0 _
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | s2 i =>
    cases hbi' : b' i with
    | true =>
      have hs4f : π (.s4 i) = false := hs4f_of_true i hbi'
      have hs5f : π (.s5 i) = false := hs5f_of_true i hbi'
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 hs4f hs5f).2.1 rfl
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
    | false =>
      obtain ⟨L4, hL4_lim, _, hL4_le⟩ := hs4_zero_lim i hbi'
      obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
      have hD_lim : Tendsto (fun γ =>
          vScale hd pf π (.s4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (L4 - Lsn)) := by
        have hcomb : Tendsto (fun γ =>
            (vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            γ ^ (2 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b)) :=
          (hL4_lim.sub ((tendsto_pow_one_left _).mul hsn_lim)).sub
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
        have hv : L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b = L4 - Lsn := by ring
        rw [hv] at hcomb
        exact hcomb.congr' (Eventually.of_forall (fun γ => by ring))
      filter_upwards [eventually_in_Ioo, eventually_neg_of_tendsto_neg hD_lim (by linarith)] with γ ⟨h0, h1⟩ hD
      have hdel := (deltaScale_s_all_one hd pf π i h0 h1 rfl rfl rfl).2.1
      have hpow : 0 < γ ^ (2 * pathUnit d) := pow_pos h0 _
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | s3 i =>
    cases hbi' : b' i with
    | true =>
      have hs4f : π (.s4 i) = false := hs4f_of_true i hbi'
      have hs5f : π (.s5 i) = false := hs5f_of_true i hbi'
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 hs4f hs5f).1
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
    | false =>
      obtain ⟨L4, hL4_lim, _, hL4_le⟩ := hs4_zero_lim i hbi'
      obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
      have hD_lim : Tendsto (fun γ =>
          vScale hd pf π (.s4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (L4 - Lsn)) := by
        have hcomb : Tendsto (fun γ =>
            (vScale hd pf π (.s4 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            γ ^ (2 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b)) :=
          (hL4_lim.sub ((tendsto_pow_one_left _).mul hsn_lim)).sub
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul (hsb_lim ⟨0, by omega⟩))
        have hv : L4 - 1 * Lsn - (1 - 1) * encCycleLim hd pf b = L4 - Lsn := by ring
        rw [hv] at hcomb
        exact hcomb.congr' (Eventually.of_forall (fun γ => by ring))
      filter_upwards [eventually_in_Ioo, eventually_neg_of_tendsto_neg hD_lim (by linarith)] with γ ⟨h0, h1⟩ hD
      have hdel := (deltaScale_s_all_one hd pf π i h0 h1 rfl rfl rfl).1
      have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
      simpa [piStep2, b', hbi'] using coreUpdateAt_of_neg (by rw [hdel]; nlinarith)
  | s4 i =>
    cases hs5 : π (.s5 i) with
    | false =>
      obtain ⟨Lc, hLc_lim, _, hLc_le, _⟩ := hsc_lim i
      obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
      have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (Lc - Lsn + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2)) := by
        have hcomb : Tendsto (fun γ =>
            γ ^ (2 * pathUnit d) * ((vScale hd pf π (.sc i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
              (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) +
            fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 (1 * (Lc - Lsn) + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0)) :=
          (((((tendsto_pow_one_left _).mul (hLc_lim.sub hsn_lim)).add (tendsto_fRat hd pf i)).sub
            ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub tendsto_const_nhds).sub
            (tendsto_rTerm_zero hd pf i)
        have hv : 1 * (Lc - Lsn) + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0 =
            Lc - Lsn + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
        rw [deltaScale_s4_when_s5_false hd pf π i h0 h1 (ne_of_gt hF0) hs5]; ring
      filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
      exact coreUpdateAt_of_neg hγ
    | true =>
      -- π(s5 i) = true => i > κ => π(sc i) = false = π(sz i), so vScale (sc i) = vScale (sz i)!
      have higt : κ.1 < i.1 := by
        have : decide (κ.1 < i.1 ∧ b i = false) = true := hs5
        rw [decide_eq_true_eq] at this; exact this.1
      have hscf : π (.sc i) = false := by
        simp only [π, piStep1, decide_eq_false_iff_not]; omega
      have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (2 * fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 4)) := by
        have hcomb : Tendsto (fun γ =>
            (fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2) -
            (rTerm hd pf i γ - γ ^ pathUnit d * (fRat hd pf i γ + 1 / 4)))
            (𝓝[<] (1 : ℝ))
            (𝓝 ((fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2) -
              (0 - 1 * (fLim hd pf i + 1 / 4)))) :=
          (((tendsto_fRat hd pf i).sub ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub
            tendsto_const_nhds).sub
            ((tendsto_rTerm_zero hd pf i).sub ((tendsto_pow_one_left _).mul ((tendsto_fRat hd pf i).add tendsto_const_nhds)))
        have hv : (fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2) -
            (0 - 1 * (fLim hd pf i + 1 / 4)) =
            2 * fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 4 := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
        have hsc_sz : vScale hd pf π (.sc i) γ = vScale hd pf π (.sz i) γ := by
          have ec := vScale_eq_qScale hd pf π (.sc i) h0 h1
          have ez := vScale_eq_qScale hd pf π (.sz i) h0 h1
          rw [hscf, qScale_eq] at ec
          change vScale hd pf π (.sz i) γ = qScale hd pf π (.sz i) false γ at ez
          rw [qScale_eq] at ez
          have hzc : blockDiscRew hd pf (.sc i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
          have hzz : blockDiscRew hd pf (.sz i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
          simp only [hzc, hzz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
            blockTarget, ite_true, one_mul] at ec ez
          rw [ec, ez]
        unfold deltaScale; rw [qScale_eq, qScale_eq]
        have e5 := vScale_eq_qScale hd pf π (.s5 i) h0 h1
        rw [hs5, qScale_eq] at e5
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at e5 ⊢
        rw [e5, hsc_sz]
        have hs4t : blockDiscRew hd pf (.s4 i) true γ / scaleDen hd pf γ =
            fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 := by
          rw [blockDiscRew_s4_true]; unfold scaleDen fRat; field_simp [ne_of_gt h0, ne_of_gt hF0]; ring
        have hR := div_scaleDen_s4_false_s5_true hd pf i h0 (ne_of_gt hF0)
        rw [add_div, mul_div_assoc] at hR
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hs4t, hp2]; linarith
      have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
      have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
      filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
      exact coreUpdateAt_of_neg hγ
  | s5 i =>
    obtain ⟨_, Lsn, _, _, hsn_lim, _, hLsn_ge, _⟩ := hs_info i
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s5 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) - Lsn - fLim hd pf i - 1 / 4)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * ((vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
            (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)) -
          fRat hd pf i γ - 1 / 4)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j) - Lsn) -
            fLim hd pf i - 1 / 4)) :=
        (((tendsto_pow_one_left _).mul ((hsz_lim i).sub hsn_lim)).sub (tendsto_fRat hd pf i)).sub tendsto_const_nhds
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      rw [deltaScale_s5_eq hd pf π i h0 (ne_of_gt hF0)]; ring
    have hsum := sum_fLim_le hd pf i
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sb i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.2 hbi
      simpa [π, piStep1, piStep2, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.1 hbi hbi rfl
      simpa [piStep2, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb1 i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.1 hbi
      simpa [π, piStep1, piStep2, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.1 hbi rfl
      simpa [piStep2, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb2 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.1 rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb4 i =>
    obtain ⟨Ls, Lsn, hs_l, hs1_l, hsn_l, hLs_le, _, hLsn_le⟩ := hs_info i
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      hs_l hs1_l hsn_l hLs_le hLs_le hLsn_le).1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sd =>
    obtain ⟨L0, hL0_lim, _, _, hL0_zero⟩ := hs_back 0 (by omega)
    have hex0 : ∃ j : Fin d, 0 ≤ j.1 ∧ b' j = false := by
      obtain ⟨k, hk, hbf⟩ := exists_zero_of_not_allOnes hb'
      exact ⟨⟨k, hk⟩, Nat.zero_le _, hbf⟩
    have hL0_le : L0 ≤ fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := hL0_zero hex0
    have hdiff_lim : Tendsto (deltaScale hd pf π .sd) (𝓝[<] (1 : ℝ))
        (𝓝 (L0 - 4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
      have hs0_lim : Tendsto (fun γ => vScale hd pf π (.s ⟨0, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 L0) := by
        have hd0 : 0 < d := by omega
        simpa [sOrSd, hd0] using hL0_lim
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.s ⟨0, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
          4 * fRat hd pf ⟨d - 1, by omega⟩ γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (1 * L0 - 4 * fLim hd pf ⟨d - 1, by omega⟩)) :=
        ((tendsto_pow_one_left _).mul hs0_lim).sub ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      unfold deltaScale; rw [qScale_eq, qScale_eq]
      have hz1 : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sd_false hd pf h0]; ring
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sbd =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .sbd γ rfl)
  | sc i =>
    have hsc := eventually_deltaScale_sc_of_S3_false hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    filter_upwards [hsc] with γ hγ
    by_cases hle : i.1 ≤ κ.1 + 1
    · have hall : ∀ j : Fin d, j.1 < i.1 → π (.sc j) = true := fun j hj => by
        simp only [π, piStep1, decide_eq_true_eq]; omega
      split_ifs at hγ
      have hpi : piStep2 b hb (.sc i) = true := by simp [piStep2, κ, hle]
      rw [hpi]; exact coreUpdateAt_of_pos hγ
    · have hnot : ¬ (∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) := by
        intro hall
        have := hall ⟨κ.1 + 1, by omega⟩ (by dsimp; omega)
        simp only [π, piStep1, decide_eq_true_eq] at this; omega
      split_ifs at hγ
      have hpi : piStep2 b hb (.sc i) = false := by simp [piStep2, κ, hle]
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
    obtain ⟨Ls, Lsn, hs_l, hs1_l, hsn_l, hLs_le, _, hLsn_le⟩ := hs_info i
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      hs_l hs1_l hsn_l hLs_le hLs_le hLsn_le).2.1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr1 i =>
    obtain ⟨Ls, Lsn, hs_l, hs1_l, hsn_l, hLs_le, _, hLsn_le⟩ := hs_info i
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      hs_l hs1_l hsn_l hLs_le hLs_le hLsn_le).2.2.1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr2 i =>
    obtain ⟨Ls, Lsn, hs_l, hs1_l, hsn_l, hLs_le, _, hLsn_le⟩ := hs_info i
    filter_upwards [(eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      hs_l hs1_l hsn_l hLs_le hLs_le hLsn_le).2.2.2] with γ hγ
    exact coreUpdateAt_of_neg hγ

end RefuteHowardQuarter
