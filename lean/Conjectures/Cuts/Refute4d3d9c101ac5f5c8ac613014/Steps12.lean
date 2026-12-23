import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterHelpers

namespace RefuteHowardQuarter

open Finset Filter Topology

/-- Core Howard update condition at discount γ : ℝ. -/
def coreUpdateOK {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π π' : CoreState d → Bool) (γ : ℝ) : Prop :=
  ∀ u : CoreState d,
    (if (if π u then deltaScale hd pf π u γ < 0 else 0 < deltaScale hd pf π u γ)
      then !(π u) else π u) = π' u

lemma coreUpdateAt_of_pos {d : ℕ} {hd : 3 ≤ d} {pf : PolyFamily d}
    {π : CoreState d → Bool} {u : CoreState d} {γ : ℝ}
    (h : 0 < deltaScale hd pf π u γ) :
    (if (if π u then deltaScale hd pf π u γ < 0 else 0 < deltaScale hd pf π u γ)
      then !(π u) else π u) = true := by
  cases hpi : π u with
  | false => simp [h]
  | true =>
    have hnot : ¬ (deltaScale hd pf π u γ < 0) := by linarith
    simp [hnot]

lemma coreUpdateAt_of_neg {d : ℕ} {hd : 3 ≤ d} {pf : PolyFamily d}
    {π : CoreState d → Bool} {u : CoreState d} {γ : ℝ}
    (h : deltaScale hd pf π u γ < 0) :
    (if (if π u then deltaScale hd pf π u γ < 0 else 0 < deltaScale hd pf π u γ)
      then !(π u) else π u) = false := by
  cases hpi : π u with
  | false =>
    have hnot : ¬ (0 < deltaScale hd pf π u γ) := by linarith
    simp [hnot]
  | true => simp [h]

lemma coreUpdateAt_of_zero {d : ℕ} {hd : 3 ≤ d} {pf : PolyFamily d}
    {π : CoreState d → Bool} {u : CoreState d} {γ : ℝ}
    (h : deltaScale hd pf π u γ = 0) :
    (if (if π u then deltaScale hd pf π u γ < 0 else 0 < deltaScale hd pf π u γ)
      then !(π u) else π u) = π u := by
  cases hpi : π u <;> simp [h]

lemma deltaScale_single_action {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) (γ : ℝ)
    (hu : hasTwoActions u = false) :
    deltaScale hd pf π u γ = 0 := by
  unfold deltaScale qScale
  have heff : effAction u true = effAction u false := by simp [effAction, hu]
  have hlen : blockLen u true = blockLen u false := by unfold blockLen; rw [heff]
  have hrew : blockDiscRew hd pf u true γ = blockDiscRew hd pf u false γ := by
    unfold blockDiscRew
    rw [hlen]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold blockStepRew; simp [heff]
  rw [heff, hlen, hrew, sub_self]

/-- Helper for s5 delta: -PG/(4*PF0) cancels identically! -/
lemma deltaScale_s5_eq {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hF0 : evalPF pf ⟨0, by omega⟩ γ ≠ 0) :
    deltaScale hd pf π (.s5 i) γ =
      γ ^ pathUnit d * (vScale hd pf π (.sz i) γ - vScale hd pf π (nextS i) γ) -
      fRat hd pf i γ - 1 / 4 := by
  unfold deltaScale
  rw [qScale_eq, qScale_eq]
  simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
  rw [blockDiscRew_s5_true, blockDiscRew_s5_false]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0, hF0]
  ring

/-- Helper for s4 delta when π(s5 i) = false. -/
lemma deltaScale_s4_when_s5_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF0 : evalPF pf ⟨0, by omega⟩ γ ≠ 0) (hs5 : π (.s5 i) = false) :
    deltaScale hd pf π (.s4 i) γ =
      γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc i) γ - vScale hd pf π (nextS i) γ) +
      fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ := by
  unfold deltaScale
  rw [qScale_eq, qScale_eq]
  have e5 := vScale_eq_qScale hd pf π (.s5 i) hγ0 hγ1
  rw [hs5, qScale_eq] at e5
  simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at e5 ⊢
  rw [e5]
  have hR := div_scaleDen_s4_false hd pf i hγ0
  rw [add_div, mul_div_assoc] at hR
  have hs4t : blockDiscRew hd pf (.s4 i) true γ / scaleDen hd pf γ =
      fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 := by
    rw [blockDiscRew_s4_true]
    unfold scaleDen fRat
    field_simp [ne_of_gt hγ0, hF0]
    ring
  rw [hs4t]
  have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
  rw [hp2]
  linarith

/-- Helper: S3 and sb4 all stay false whenever vScale (s i), vScale (s1 i), vScale (nextS i) - vScale (sb 0)
    have limits <= 4 * fLim (d - 1) and S3 = false. -/
lemma eventually_S3_sb4_neg {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {L_sb L_s L_s1 L_sn : ℝ}
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false)
    (hsb0 : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb))
    (hsb_next : Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb))
    (hs_lim : Tendsto (fun γ => vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L_s))
    (hs1_lim : Tendsto (fun γ => vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L_s1))
    (hsn_lim : Tendsto (fun γ => vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L_sn))
    (hLs_le : L_s ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩)
    (hLs1_le : L_s1 ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩)
    (hLsn_le : L_sn ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩) :
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf π (.sb4 i) γ < 0) ∧
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf π (.sr0 i) γ < 0) ∧
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf π (.sr1 i) γ < 0) ∧
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf π (.sr2 i) γ < 0) := by
  obtain ⟨hb4, ⟨L0, hL0, hL0_0, _⟩, ⟨L1, hL1, hL1_0, _⟩, ⟨L2, hL2, hL2_0, _⟩⟩ :=
    tendsto_S3_sb4_a0_bounds hd pf π i hS3 hsb0 hsb_next
  have hfd_pos : 1 ≤ fLim hd pf ⟨d - 1, by omega⟩ := fLim_ge_one hd pf ⟨d - 1, by omega⟩
  have hfi_pos : 1 ≤ fLim hd pf i := fLim_ge_one hd pf i
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- sb4 i
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sb4 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ + L_s)) := by
      have hcomb : Tendsto (fun γ => -8 * fRat hd pf ⟨d - 1, by omega⟩ γ +
          γ ^ pathUnit d * (vScale hd pf π (.s i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
          (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * L_s + (1 - 1) * L_sb)) :=
        (((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).add
          ((tendsto_pow_one_left _).mul hs_lim)).add
          (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
      have hv : -8 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * L_s + (1 - 1) * L_sb =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ + L_s := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sb4_true hd pf i h0]; ring
    have hdiff : Tendsto (deltaScale hd pf π (.sb4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ + L_s - 0)) :=
      (hq1.sub hb4).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    exact eventually_neg_of_tendsto_neg hdiff (by linarith)
  · -- sr0 i
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr0 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_sn)) := by
      have h1sub : Tendsto (fun γ : ℝ => 1 - γ ^ pathUnit d) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_one_left (pathUnit d))
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ + (1 - γ ^ pathUnit d)) +
          γ ^ (6 * pathUnit d) * (vScale hd pf π (nextS i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
          (γ ^ (6 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + 1 * L_sn + (1 - 1) * L_sb)) :=
        (((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add h1sub).add
          ((tendsto_pow_one_left _).mul hsn_lim)).add
          (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + 1 * L_sn + (1 - 1) * L_sb =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_sn := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true]
      rw [div_scaleDen_sr0_true hd pf i h0 (ne_of_gt hF0)]; ring
    have hdiff : Tendsto (deltaScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_sn - L0)) :=
      (hq1.sub hL0).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    exact eventually_neg_of_tendsto_neg hdiff (by linarith)
  · -- sr1 i
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr1 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1)) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ) +
          γ ^ pathUnit d * (vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
          (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * L_s1 + (1 - 1) * L_sb)) :=
        ((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add
          ((tendsto_pow_one_left _).mul hs1_lim)).add
          (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * L_s1 + (1 - 1) * L_sb =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sr1_true hd pf i h0]; ring
    have hdiff : Tendsto (deltaScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1 - L1)) :=
      (hq1.sub hL1).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    exact eventually_neg_of_tendsto_neg hdiff (by linarith)
  · -- sr2 i
    have hq1 : Tendsto (fun γ => qScale hd pf π (.sr2 i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1)) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ) +
          γ ^ pathUnit d * (vScale hd pf π (.s1 i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
          (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * L_s1 + (1 - 1) * L_sb)) :=
        ((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add
          ((tendsto_pow_one_left _).mul hs1_lim)).add
          (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + 1 * L_s1 + (1 - 1) * L_sb =
          -8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
      rw [qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sr2_true hd pf i h0]; ring
    have hdiff : Tendsto (deltaScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + L_s1 - L2)) :=
      (hq1.sub hL2).congr' (Eventually.of_forall (fun γ => by unfold deltaScale; ring))
    exact eventually_neg_of_tendsto_neg hdiff (by linarith)

/-- Iteration 1 (Appendix A.1): piEnc b -> piStep1 b hb. -/
theorem step1_eventually_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), coreUpdateOK hd pf (piEnc b) (piStep1 b hb) γ := by
  let π := piEnc b
  have hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have hs_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.s i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
    intro i γ h0 h1
    apply vScale_s_step hd pf π i h0 h1
    cases hbi : b i with
    | false => exact Or.inl hbi
    | true => exact Or.inr ⟨hbi, rfl, rfl, rfl, rfl, rfl⟩
  have hsb_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
    intro i γ h0 h1
    apply vScale_sb_step hd pf π i h0 h1
    cases hbi : b i with
    | false => exact Or.inl hbi
    | true => exact Or.inr ⟨hbi, hbi, hbi, hbi, rfl⟩
  obtain ⟨hsd_lim, hs_lim⟩ := tendsto_vScale_s_cycle hd pf π b rfl hs_step
  obtain ⟨hsbd_lim, hsb_lim⟩ := tendsto_vScale_sb_cycle hd pf π b hsb_step
  have hnextS_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextS i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i; unfold nextS; split_ifs with h
    · exact hs_lim ⟨i.1 + 1, h⟩
    · exact hsd_lim
  have hnextSb_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i; unfold nextSb; split_ifs with h
    · exact hsb_lim ⟨i.1 + 1, h⟩
    · exact hsbd_lim
  have hs1_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (.s1 i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    intro i
    have hcomb : Tendsto (fun γ => γ ^ (3 * pathUnit d) * rTerm hd pf i γ +
        γ ^ (5 * pathUnit d) * vScale hd pf π (nextS i) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 * 0 + 1 * encCycleLim hd pf b)) :=
      ((tendsto_pow_one_left _).mul (tendsto_rTerm_zero hd pf i)).add ((tendsto_pow_one_left _).mul (hnextS_lim i))
    rw [mul_zero, zero_add, one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    have e1 := vScale_eq_qScale hd pf π (.s1 i) h0 h1
    have e2 := vScale_eq_qScale hd pf π (.s2 i) h0 h1
    have e3 := vScale_eq_qScale hd pf π (.s3 i) h0 h1
    have e4 := vScale_eq_qScale hd pf π (.s4 i) h0 h1
    have e5 := vScale_eq_qScale hd pf π (.s5 i) h0 h1
    change vScale hd pf π (.s1 i) γ = qScale hd pf π (.s1 i) true γ at e1
    change vScale hd pf π (.s2 i) γ = qScale hd pf π (.s2 i) true γ at e2
    change vScale hd pf π (.s3 i) γ = qScale hd pf π (.s3 i) true γ at e3
    change vScale hd pf π (.s4 i) γ = qScale hd pf π (.s4 i) false γ at e4
    change vScale hd pf π (.s5 i) γ = qScale hd pf π (.s5 i) false γ at e5
    rw [qScale_eq] at e1 e2 e3 e4 e5
    have hz1 : blockDiscRew hd pf (.s1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz2 : blockDiscRew hd pf (.s2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz3 : blockDiscRew hd pf (.s3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp only [hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5]
    have hR := div_scaleDen_s4_false hd pf i h0
    rw [add_div, mul_div_assoc] at hR
    have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hp5 : γ ^ (5 * pathUnit d) =
        γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d))) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [← hR, hp3, hp5]; ring
  unfold coreUpdateOK
  rw [Filter.eventually_all]
  intro u
  cases u with
  | s i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.1 rfl rfl rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s1 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.1 rfl rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s2 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.1 rfl
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | s4 i =>
    obtain ⟨Lc, hLc_lim, _, _, hLc_all, hLc_ex⟩ :=
      tendsto_vScale_sc_sub_sb0 hd pf π hS3 (hsb_lim ⟨0, by omega⟩) i.1 i.2
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2)) := by
      have hsc_sn : Tendsto (fun γ => vScale hd pf π (.sc i) γ - vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 Lc) := by
        have hsub := hLc_lim.sub ((hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩))
        rw [sub_self, sub_zero] at hsub
        exact hsub.congr' (Eventually.of_forall (fun γ => by simp only [Fin.eta]; ring))
      have hcomb : Tendsto (fun γ =>
          γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc i) γ - vScale hd pf π (nextS i) γ) +
          fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0)) :=
        (((((tendsto_pow_one_left _).mul hsc_sn).add (tendsto_fRat hd pf i)).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub tendsto_const_nhds).sub
          (tendsto_rTerm_zero hd pf i)
      have hv : 1 * Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0 =
          Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      exact (deltaScale_s4_when_s5_false hd pf π i h0 h1 (ne_of_gt hF0) rfl).symm
    by_cases hilt : i.1 < (leastZero b hb).1
    · have hLc : Lc = 4 * fLim hd pf ⟨d - 1, by omega⟩ :=
        hLc_all (fun j hj => leastZero_lt b hb j (by omega))
      have hpos : 0 < Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by
        have := fLim_ge_one hd pf i; linarith
      filter_upwards [eventually_pos_of_tendsto_pos hdiff_lim hpos] with γ hγ
      simpa [piStep1, hilt] using coreUpdateAt_of_pos hγ
    · have hLc : Lc ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j :=
        hLc_ex ⟨leastZero b hb, by omega, leastZero_spec b hb⟩
      have hsum := sum_fLim_le hd pf i
      have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
      have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
      have hneg : Lc + fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 < 0 := by linarith
      filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim hneg] with γ hγ
      simpa [piStep1, hilt] using coreUpdateAt_of_neg hγ
  | s5 i =>
    have hsz_sn : Tendsto (fun γ => vScale hd pf π (.sz i) γ - vScale hd pf π (nextS i) γ)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j)) := by
      have h1 := tendsto_vScale_sz_sub_sb0 hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
      have h2 := (hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩)
      rw [sub_self] at h2
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      exact hsub.congr' (Eventually.of_forall (fun γ => by ring))
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s5 i)) (𝓝[<] (1 : ℝ))
        (𝓝 ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j) -
          fLim hd pf i - 1 / 4)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.sz i) γ - vScale hd pf π (nextS i) γ) -
          fRat hd pf i γ - 1 / 4)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j) -
            fLim hd pf i - 1 / 4)) :=
        (((tendsto_pow_one_left _).mul hsz_sn).sub (tendsto_fRat hd pf i)).sub tendsto_const_nhds
      rw [one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      exact (deltaScale_s5_eq hd pf π i h0 (ne_of_gt hF0)).symm
    by_cases hcond : (leastZero b hb).1 < i.1 ∧ b i = false
    · have hmem_k : leastZero b hb ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_of_lt hcond.1, leastZero_spec b hb⟩
      have hmem_i : i ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_rfl, hcond.2⟩
      have hne : leastZero b hb ≠ i := fun h => by rw [h] at hcond; exact lt_irrefl _ hcond.1
      have hpair : ({leastZero b hb, i} : Finset (Fin d)) ⊆
          Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ge : fLim hd pf (leastZero b hb) + fLim hd pf i ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j := by
        have h1 : ∑ j ∈ ({leastZero b hb, i} : Finset (Fin d)), fLim hd pf j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)
        rw [Finset.sum_pair hne] at h1
        exact h1
      have hk1 := fLim_ge_one hd pf (leastZero b hb)
      filter_upwards [eventually_pos_of_tendsto_pos hdiff_lim (by linarith)] with γ hγ
      have hpi : piStep1 b hb (.s5 i) = true := by
        simp only [piStep1, decide_eq_true_eq]
        exact hcond
      rw [hpi]; exact coreUpdateAt_of_pos hγ
    · have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j ≤
          fLim hd pf i := by
        by_cases hbi : b i = true
        · have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false) ⊆
              Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_contra hge
            have : j = i := Fin.ext (by omega)
            rw [this, hbi] at hj; cases hj.2
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), fLim hd pf j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)
          have h2 := sum_fLim_lt hd pf i
          linarith
        · have hbf : b i = false := by cases h : b i <;> simp_all
          have hle : i.1 ≤ (leastZero b hb).1 := by
            by_contra hgt; exact hcond ⟨by omega, hbf⟩
          have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false) ⊆ {i} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_singleton]
            by_contra hne
            have hjlt : j.1 < (leastZero b hb).1 := by
              have : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
              omega
            have := leastZero_lt b hb j hjlt
            rw [this] at hj; cases hj.2
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ b j = false), fLim hd pf j ≤
              ∑ j ∈ ({i} : Finset (Fin d)), fLim hd pf j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)
          simpa using h1
      filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
      have hpi : piStep1 b hb (.s5 i) = false := by
        simp only [piStep1, decide_eq_false_iff_not]
        exact hcond
      rw [hpi]; exact coreUpdateAt_of_neg hγ
  | sb i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.2 hbi
      simpa [π, piEnc, piStep1, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.2.1 hbi hbi hbi
      simpa [piStep1, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb1 i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.2.1 hbi
      simpa [π, piEnc, piStep1, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.2.1 hbi hbi
      simpa [piStep1, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb2 i =>
    cases hbi : b i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.2.1 hbi
      simpa [π, piEnc, piStep1, hbi] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).2.1 hbi
      simpa [piStep1, hbi] using coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb3 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
    have hL := (deltaScale_sb_ladder hd pf π i h0 h1 rfl).1
    exact coreUpdateAt_of_pos (by rw [hL]; positivity)
  | sb4 i =>
    have hneg := (eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (by simpa using (hs_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hs1_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)).1
    filter_upwards [hneg] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sd =>
    filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨d - 1, by omega⟩,
      eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hFd hF0
    have heq_cyc : vScale hd pf π (.s ⟨0, by omega⟩) γ = vScale hd pf π (.sb ⟨0, by omega⟩) γ := by
      rw [vScale_s0_cycle hd pf π b h0 h1 rfl (fun i => hs_step i h0 h1),
        vScale_sb0_cycle hd pf π b h0 h1 (fun i => hsb_step i h0 h1)]
    have hdel : deltaScale hd pf π .sd γ = -(4 * fRat hd pf ⟨d - 1, by omega⟩ γ) := by
      unfold deltaScale; rw [qScale_eq, qScale_eq]
      have hz1 : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sd_false hd pf h0, heq_cyc]; ring
    have hfpos : 0 < fRat hd pf ⟨d - 1, by omega⟩ γ := div_pos hFd hF0
    exact coreUpdateAt_of_neg (by rw [hdel]; linarith)
  | sbd =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .sbd γ rfl)
  | sc i =>
    have hsc := eventually_deltaScale_sc_of_S3_false hd pf π i hS3 (hsb_lim ⟨0, by omega⟩)
    filter_upwards [hsc] with γ hγ
    by_cases hle : i.1 ≤ (leastZero b hb).1
    · have hall : ∀ j : Fin d, j.1 < i.1 → π (.sc j) = true := fun j hj =>
        leastZero_lt b hb j (by omega)
      split_ifs at hγ
      have hpi : piStep1 b hb (.sc i) = true := by simp [piStep1, hle]
      rw [hpi]; exact coreUpdateAt_of_pos hγ
    · have hnot : ¬ (∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) := by
        intro hall
        have := hall (leastZero b hb) (by omega)
        change b (leastZero b hb) = true at this
        rw [leastZero_spec b hb] at this; cases this
      split_ifs at hγ
      have hpi : piStep1 b hb (.sc i) = false := by simp [piStep1, hle]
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
    have hneg := (eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (by simpa using (hs_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hs1_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)).2.1
    filter_upwards [hneg] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr1 i =>
    have hneg := (eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (by simpa using (hs_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hs1_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)).2.2.1
    filter_upwards [hneg] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr2 i =>
    have hneg := (eventually_S3_sb4_neg hd pf π i hS3 (hsb_lim ⟨0, by omega⟩) (hnextSb_lim i)
      (by simpa using (hs_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hs1_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by simpa using (hnextS_lim i).sub (hsb_lim ⟨0, by omega⟩))
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)
      (by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith)).2.2.2
    filter_upwards [hneg] with γ hγ
    exact coreUpdateAt_of_neg hγ

end RefuteHowardQuarter
