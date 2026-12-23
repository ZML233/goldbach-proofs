import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore

namespace RefuteHowardQuarter

open Finset Filter Topology

lemma eventually_pos_of_tendsto_pos {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 L)) (hL : 0 < L) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < f γ :=
  hf.eventually (lt_mem_nhds hL)

lemma eventually_neg_of_tendsto_neg {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 L)) (hL : L < 0) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), f γ < 0 :=
  hf.eventually (gt_mem_nhds hL)

lemma tendsto_sub_of_affine {f g : ℝ → ℝ} {L_f L_g : ℝ} {m : ℕ}
    (hf : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 L_f))
    (hg : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 L_g)) :
    Tendsto (fun γ => f γ + γ ^ m * g γ - g γ) (𝓝[<] (1 : ℝ)) (𝓝 L_f) := by
  have h1 : Tendsto (fun γ => f γ + (γ ^ m - 1) * g γ) (𝓝[<] (1 : ℝ)) (𝓝 (L_f + (1 - 1) * L_g)) :=
    hf.add (((tendsto_pow_one_left m).sub tendsto_const_nhds).mul hg)
  have h2 : L_f + (1 - 1) * L_g = L_f := by ring
  rw [h2] at h1
  exact h1.congr' (Eventually.of_forall (fun γ => by ring))

/-- When the s-cycle encodes b and sd = true, every s i and sd tends to encCycleLim b. -/
lemma tendsto_vScale_s_cycle {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool)
    (hsd : π .sd = true)
    (hstep : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.s i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ) :
    Tendsto (vScale hd pf π .sd) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) ∧
    ∀ i : Fin d, Tendsto (vScale hd pf π (.s i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
  have hs0 : Tendsto (vScale hd pf π (.s ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    refine (tendsto_encCycleSum hd pf b).congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    exact (vScale_s0_cycle hd pf π b h0 h1 hsd (fun i => hstep i h0 h1)).symm
  have hsd_lim : Tendsto (vScale hd pf π .sd) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    have hmul : Tendsto (fun γ => γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 * encCycleLim hd pf b)) :=
      (tendsto_pow_one_left (pathUnit d)).mul hs0
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    rw [vScale_eq_qScale hd pf π .sd h0 h1, hsd, qScale_eq]
    have hz : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
  refine ⟨hsd_lim, fun i => ?_⟩
  have hsum0 : Tendsto (fun γ =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
        if b j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum_real _ _ _ (fun j _ => ?_)
    cases hbj : b j with
    | false => simpa using tendsto_const_nhds
    | true =>
      simpa using (tendsto_pow_one_left ((6 * (j.1 - i.1) + 4) * pathUnit d)).mul (tendsto_rTerm_zero hd pf j)
  have hcomb : Tendsto (fun γ =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
        if b j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0) +
      γ ^ (6 * (d - i.1) * pathUnit d) * vScale hd pf π .sd γ)
      (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * encCycleLim hd pf b)) :=
    hsum0.add ((tendsto_pow_one_left _).mul hsd_lim)
  rw [zero_add, one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
  have hc := vScale_s_chain hd pf π b h0 h1 (fun j => hstep j h0 h1) i.1 (by omega)
  simp only [i.2, dite_true, Fin.eta] at hc
  exact hc.symm

/-- When the sb-cycle encodes b, every sb i and sbd tends to encCycleLim b. -/
lemma tendsto_vScale_sb_cycle {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool)
    (hstep : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ) :
    Tendsto (vScale hd pf π .sbd) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) ∧
    ∀ i : Fin d, Tendsto (vScale hd pf π (.sb i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
  have hs0 : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    refine (tendsto_encCycleSum hd pf b).congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    exact (vScale_sb0_cycle hd pf π b h0 h1 (fun i => hstep i h0 h1)).symm
  have hsbd_lim : Tendsto (vScale hd pf π .sbd) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
    have hmul : Tendsto (fun γ => γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 * encCycleLim hd pf b)) :=
      (tendsto_pow_one_left (pathUnit d)).mul hs0
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    rw [vScale_eq_qScale hd pf π .sbd h0 h1, qScale_eq]
    have hz : blockDiscRew hd pf .sbd (π .sbd) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
      cases π .sbd <;> rfl)
    simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
  refine ⟨hsbd_lim, fun i => ?_⟩
  have hsum0 : Tendsto (fun γ =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
        if b j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum_real _ _ _ (fun j _ => ?_)
    cases hbj : b j with
    | false => simpa using tendsto_const_nhds
    | true =>
      simpa using (tendsto_pow_one_left ((6 * (j.1 - i.1) + 4) * pathUnit d)).mul (tendsto_rTerm_zero hd pf j)
  have hcomb : Tendsto (fun γ =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => i.1 ≤ j.1),
        if b j then γ ^ ((6 * (j.1 - i.1) + 4) * pathUnit d) * rTerm hd pf j γ else 0) +
      γ ^ (6 * (d - i.1) * pathUnit d) * vScale hd pf π .sbd γ)
      (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * encCycleLim hd pf b)) :=
    hsum0.add ((tendsto_pow_one_left _).mul hsbd_lim)
  rw [zero_add, one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
  have hc := vScale_sb_chain hd pf π b h0 h1 (fun j => hstep j h0 h1) i.1 (by omega)
  simp only [i.2, dite_true, Fin.eta] at hc
  exact hc.symm

/-- Value gap between encCycleLim (bitSucc b) and encCycleLim b is >= 16 * fLim (d - 1) (eq. 2.14 & A.25). -/
lemma encCycleLim_bitSucc_sub {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    16 * fLim hd pf ⟨d - 1, by omega⟩ ≤ encCycleLim hd pf (bitSucc b hb) - encCycleLim hd pf b := by
  set κ := leastZero b hb
  have hdiff : encCycleLim hd pf (bitSucc b hb) - encCycleLim hd pf b =
      4 * (gLim hd pf κ - ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < κ.1), gLim hd pf j) := by
    unfold encCycleLim
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hsplit : ∑ i : Fin d,
        ((if bitSucc b hb i then gLim hd pf i else 0) - (if b i then gLim hd pf i else 0)) =
        gLim hd pf κ - ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < κ.1), gLim hd pf j := by
      have hterm : ∀ i : Fin d,
          ((if bitSucc b hb i then gLim hd pf i else 0) - (if b i then gLim hd pf i else 0)) =
          (if i = κ then gLim hd pf κ else 0) -
          (if i.1 < κ.1 then gLim hd pf i else 0) := by
        intro i
        unfold bitSucc
        by_cases hlt : i.1 < κ.1
        · have hne : i ≠ κ := fun h => by subst h; omega
          have hbi : b i = true := leastZero_lt b hb i hlt
          have hnotle : ¬ (leastZero b hb ≤ i) := by rw [Fin.le_def]; exact not_le_of_gt hlt
          simp [hlt, hne, hbi, hnotle]
        · by_cases heq : i.1 = κ.1
          · have hik : i = κ := Fin.ext heq
            have hbi : b κ = false := leastZero_spec b hb
            subst hik
            simp [κ, hbi]
          · have hne : i ≠ κ := fun h => heq (congrArg Fin.val h)
            have hle : leastZero b hb ≤ i := by rw [Fin.le_def]; omega
            have hne' : i.1 ≠ (leastZero b hb).1 := heq
            cases hbi : b i <;> simp [hlt, hne, hle, hne', hbi]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_filter]
    exact hsplit
  rw [hdiff]
  have hsum := sum_gLim_lt hd pf κ
  have hg0 := gLim_zero_ge hd pf
  linarith

/-- S2/S3 path evaluation when all S3 states choose a0 (Steps 1.2, 1.3, 1.4, 2.2, 3.2, 4.2). -/
lemma vScale_sz_of_S3_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hS3 : ∀ i : Fin d, π (.sr0 i) = false ∧ π (.sr1 i) = false ∧ π (.sr2 i) = false) :
    ∀ k : ℕ, (hk : k < d) →
      vScale hd pf π (.sz ⟨k, hk⟩) γ =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false),
        γ ^ ((2 * (k - j.1) + 1) * pathUnit d) * fRat hd pf j γ) +
      γ ^ ((2 * k + 3) * pathUnit d) * vScale hd pf π (.sb ⟨0, by omega⟩) γ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have e0 := vScale_eq_qScale hd pf π (.sz ⟨0, hk⟩) hγ0 hγ1
    have hzm1 : vScale hd pf π .szm1 γ = γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ := by
      rw [vScale_eq_qScale hd pf π .szm1 hγ0 hγ1, qScale_eq]
      have hz : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
        cases π .szm1 <;> rfl)
      simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
    cases hsz : π (.sz ⟨0, hk⟩) with
    | false =>
      rw [hsz, qScale_eq] at e0
      have er := vScale_eq_qScale hd pf π (.sr0 ⟨0, hk⟩) hγ0 hγ1
      rw [(hS3 ⟨0, hk⟩).1, qScale_eq] at er
      have hz0 : blockDiscRew hd pf (.sz ⟨0, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz0, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul, prevSz, lt_self_iff_false, dite_false] at e0 er
      rw [e0, er, div_scaleDen_sr0_false hd pf ⟨0, hk⟩ hγ0, hzm1]
      have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ 0 ∧ π (.sz j) = false) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _⟩; omega
        · intro h1; rw [show j = ⟨0, hk⟩ from Fin.ext h1]; exact ⟨le_rfl, hsz⟩
      rw [hfilt, Finset.sum_singleton]
      have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      simp only [Nat.sub_self, mul_zero, zero_add, one_mul, hp3]
      ring
    | true =>
      rw [hsz, qScale_eq] at e0
      have er := vScale_eq_qScale hd pf π (.sr2 ⟨0, hk⟩) hγ0 hγ1
      rw [(hS3 ⟨0, hk⟩).2.2, qScale_eq] at er
      have hz0 : blockDiscRew hd pf (.sz ⟨0, hk⟩) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hz2 : blockDiscRew hd pf (.sr2 ⟨0, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz0, hz2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul, prevSz, lt_self_iff_false, dite_false] at e0 er
      rw [e0, er, hzm1]
      have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ 0 ∧ π (.sz j) = false) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        have hj : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hj, hsz] at h2; cases h2
      rw [hfilt, Finset.sum_empty, zero_add]
      have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      simp only [mul_zero, zero_add, hp3]
      ring
  | succ k ih =>
    intro hk
    have e0 := vScale_eq_qScale hd pf π (.sz ⟨k + 1, hk⟩) hγ0 hγ1
    have hstep_sz : vScale hd pf π (.sz ⟨k + 1, hk⟩) γ =
        (if π (.sz ⟨k + 1, hk⟩) = false then γ ^ pathUnit d * fRat hd pf ⟨k + 1, hk⟩ γ else 0) +
        γ ^ (2 * pathUnit d) * vScale hd pf π (.sz ⟨k, by omega⟩) γ := by
      cases hsz : π (.sz ⟨k + 1, hk⟩) with
      | false =>
        rw [hsz, qScale_eq] at e0
        have er := vScale_eq_qScale hd pf π (.sr0 ⟨k + 1, hk⟩) hγ0 hγ1
        rw [(hS3 ⟨k + 1, hk⟩).1, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sz ⟨k + 1, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel] at e0 er
        rw [e0, er, div_scaleDen_sr0_false hd pf ⟨k + 1, hk⟩ hγ0]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        simp [hp2]; ring
      | true =>
        rw [hsz, qScale_eq] at e0
        have er := vScale_eq_qScale hd pf π (.sr2 ⟨k + 1, hk⟩) hγ0 hγ1
        rw [(hS3 ⟨k + 1, hk⟩).2.2, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sz ⟨k + 1, hk⟩) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hz2 : blockDiscRew hd pf (.sr2 ⟨k + 1, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, hz2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel] at e0 er
        rw [e0, er]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        simp [hp2]; ring
    rw [hstep_sz, ih (by omega), mul_add, ← mul_assoc, ← pow_add]
    have hexp_end : 2 * pathUnit d + (2 * k + 3) * pathUnit d = (2 * (k + 1) + 3) * pathUnit d := by ring
    rw [hexp_end, ← add_assoc]
    congr 1
    have hsum_shift : γ ^ (2 * pathUnit d) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false),
          γ ^ ((2 * (k - j.1) + 1) * pathUnit d) * fRat hd pf j γ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false),
          γ ^ ((2 * (k + 1 - j.1) + 1) * pathUnit d) * fRat hd pf j γ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j.1 ≤ k := (Finset.mem_filter.mp hj).2.1
      rw [← mul_assoc, ← pow_add]
      congr 2
      have : k + 1 - j.1 = k - j.1 + 1 := by omega
      rw [this]; ring
    rw [hsum_shift]
    by_cases hsz : π (.sz ⟨k + 1, hk⟩) = false
    · have hsplit : Finset.univ.filter (fun j : Fin d => j.1 ≤ k + 1 ∧ π (.sz j) = false) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases heq : j.1 = k + 1
          · exact Or.inl heq
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (heq | ⟨h1, h2⟩)
          · rw [show j = ⟨k + 1, hk⟩ from Fin.ext heq]; exact ⟨le_rfl, hsz⟩
          · exact ⟨by omega, h2⟩
      have hnot : (⟨k + 1, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      simp [hsz]
    · have hsame : Finset.univ.filter (fun j : Fin d => j.1 ≤ k + 1 ∧ π (.sz j) = false) =
          Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hgt
          have heq : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at h2; exact hsz h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [hsame]; simp [hsz]

/-- Exact delta at sz_i when all S3 states choose a0: always -γ^L f_i(γ) < 0. -/
lemma deltaScale_sz_of_S3_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false) :
    deltaScale hd pf π (.sz i) γ = -(γ ^ pathUnit d * fRat hd pf i γ) := by
  unfold deltaScale
  rw [qScale_eq, qScale_eq]
  have hz0 : blockDiscRew hd pf (.sz i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
  have hz1 : blockDiscRew hd pf (.sz i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
  simp only [hz0, hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
    blockTarget, ite_true, one_mul]
  have e0 := vScale_eq_qScale hd pf π (.sr0 i) hγ0 hγ1
  have e2 := vScale_eq_qScale hd pf π (.sr2 i) hγ0 hγ1
  rw [(hS3 i).1, qScale_eq] at e0
  rw [(hS3 i).2.2, qScale_eq] at e2
  have hz2 : blockDiscRew hd pf (.sr2 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
  simp only [hz2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
    blockTarget, ite_true, one_mul] at e0 e2
  rw [e0, e2, div_scaleDen_sr0_false hd pf i hγ0]
  ring

/-- Limit of vScale (sz i) - vScale (sb 0) when all S3 states choose a0 and vScale (sb 0) converges. -/
lemma tendsto_vScale_sz_sub_sb0 {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {L_sb : ℝ}
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false)
    (hsb : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb)) :
    Tendsto (fun γ => vScale hd pf π (.sz i) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false), fLim hd pf j)) := by
  have hsum : Tendsto (fun γ =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false),
        γ ^ ((2 * (i.1 - j.1) + 1) * pathUnit d) * fRat hd pf j γ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 ∧ π (.sz j) = false), fLim hd pf j)) := by
    refine tendsto_finset_sum_real _ _ _ (fun j _ => ?_)
    simpa using (tendsto_pow_one_left _).mul (tendsto_fRat hd pf j)
  have haff := tendsto_sub_of_affine (m := (2 * i.1 + 3) * pathUnit d) hsum hsb
  refine haff.congr' ?_
  filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
  have heq := vScale_sz_of_S3_false hd pf π h0 h1 hS3 i.1 i.2
  simp only [Fin.eta] at heq
  rw [heq]

/-- Limit of vScale (sc i) - vScale (sb 0) when all S3 states choose a0 and vScale (sb 0) converges. -/
lemma tendsto_vScale_sc_sub_sb0 {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) {L_sb : ℝ}
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false)
    (hsb : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb)) :
    ∀ k : ℕ, (hk : k < d) →
      ∃ Lc : ℝ,
        Tendsto (fun γ => vScale hd pf π (.sc ⟨k, hk⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 Lc) ∧
        0 ≤ Lc ∧ Lc ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩ ∧
        ((∀ j : Fin d, j.1 ≤ k → π (.sc j) = true) → Lc = 4 * fLim hd pf ⟨d - 1, by omega⟩) ∧
        ((∃ j : Fin d, j.1 ≤ k ∧ π (.sc j) = false) →
          Lc ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k), fLim hd pf j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    cases hsc : π (.sc ⟨0, hk⟩) with
    | true =>
      refine ⟨4 * fLim hd pf ⟨d - 1, by omega⟩, ?_, ?_, le_rfl, fun _ => rfl, ?_⟩
      · have hf : Tendsto (fun γ => γ ^ (2 * pathUnit d) * (4 * fRat hd pf ⟨d - 1, by omega⟩ γ))
            (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
          simpa using (tendsto_pow_one_left (2 * pathUnit d)).mul ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
        have haff := tendsto_sub_of_affine (m := 3 * pathUnit d) hf hsb
        refine haff.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have e0 := vScale_eq_qScale hd pf π (.sc ⟨0, hk⟩) h0 h1
        have er := vScale_eq_qScale hd pf π (.sr1 ⟨0, hk⟩) h0 h1
        have em := vScale_eq_qScale hd pf π .scm1 h0 h1
        rw [hsc, qScale_eq] at e0
        rw [(hS3 ⟨0, hk⟩).2.1, qScale_eq] at er
        rw [qScale_eq] at em
        have hz0 : blockDiscRew hd pf (.sc ⟨0, hk⟩) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hz1 : blockDiscRew hd pf (.sr1 ⟨0, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, ite_false, one_mul, prevSc, lt_self_iff_false, dite_false] at e0 er em
        rw [e0, er, em, div_scaleDen_scm1 hd pf (π .scm1) h0]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hp2, hp3]; ring
      · have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith
      · rintro ⟨j, hjle, hjf⟩
        have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hj0, hsc] at hjf; cases hjf
    | false =>
      refine ⟨fLim hd pf ⟨0, hk⟩, ?_, ?_, ?_, ?_, ?_⟩
      · have hf : Tendsto (fun γ => γ ^ pathUnit d * fRat hd pf ⟨0, hk⟩ γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (fLim hd pf ⟨0, hk⟩)) := by
          simpa using (tendsto_pow_one_left (pathUnit d)).mul (tendsto_fRat hd pf ⟨0, hk⟩)
        have haff := tendsto_sub_of_affine (m := 3 * pathUnit d) hf hsb
        refine haff.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have e0 := vScale_eq_qScale hd pf π (.sc ⟨0, hk⟩) h0 h1
        have er := vScale_eq_qScale hd pf π (.sr0 ⟨0, hk⟩) h0 h1
        have em := vScale_eq_qScale hd pf π .szm1 h0 h1
        rw [hsc, qScale_eq] at e0
        rw [(hS3 ⟨0, hk⟩).1, qScale_eq] at er
        rw [qScale_eq] at em
        have hz0 : blockDiscRew hd pf (.sc ⟨0, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hzm : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
          cases π .szm1 <;> rfl)
        simp only [hz0, hzm, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, ite_false, one_mul, prevSz, lt_self_iff_false, dite_false] at e0 er em
        rw [e0, er, em, div_scaleDen_sr0_false hd pf ⟨0, hk⟩ h0]
        have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hp3]; ring
      · have := fLim_ge_one hd pf ⟨0, hk⟩; linarith
      · have := fLim_mono hd pf (i := ⟨0, hk⟩) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
        have := fLim_ge_one hd pf ⟨d - 1, by omega⟩
        linarith
      · intro hall; exfalso; have := hall ⟨0, hk⟩ le_rfl; rw [hsc] at this; cases this
      · intro _
        have hmem : (⟨0, hk⟩ : Fin d) ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ 0) := by simp
        exact Finset.single_le_sum (fun j _ => by have := fLim_ge_one hd pf j; linarith) hmem
  | succ k ih =>
    intro hk
    obtain ⟨LcPrev, hPrevLim, hPrev0, hPrev4, hPrevAll, hPrevEx⟩ := ih (by omega)
    cases hsc : π (.sc ⟨k + 1, hk⟩) with
    | true =>
      refine ⟨LcPrev, ?_, hPrev0, hPrev4, ?_, ?_⟩
      · have haff : Tendsto (fun γ =>
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (1 * LcPrev + (1 - 1) * L_sb)) :=
          ((tendsto_pow_one_left _).mul hPrevLim).add (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb)
        have hval : 1 * LcPrev + (1 - 1) * L_sb = LcPrev := by ring
        rw [hval] at haff
        refine haff.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have e0 := vScale_eq_qScale hd pf π (.sc ⟨k + 1, hk⟩) h0 h1
        have er := vScale_eq_qScale hd pf π (.sr1 ⟨k + 1, hk⟩) h0 h1
        rw [hsc, qScale_eq] at e0
        rw [(hS3 ⟨k + 1, hk⟩).2.1, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sc ⟨k + 1, hk⟩) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hz1 : blockDiscRew hd pf (.sr1 ⟨k + 1, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSc, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel] at e0 er
        rw [e0, er]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hp2]; ring
      · intro hall
        exact hPrevAll (fun j hj => hall j (by omega))
      · rintro ⟨j, hjle, hjf⟩
        have hjlt : j.1 ≤ k := by
          by_contra hgt
          have heq : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hsc] at hjf; cases hjf
        have h1 := hPrevEx ⟨j, hjlt, hjf⟩
        have hsub : Finset.univ.filter (fun u : Fin d => u.1 ≤ k) ⊆
            Finset.univ.filter (fun u : Fin d => u.1 ≤ k + 1) := by
          intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => by
          have := fLim_ge_one hd pf u; linarith))
    | false =>
      let Lsz : ℝ := fLim hd pf ⟨k + 1, hk⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j
      refine ⟨Lsz, ?_, ?_, ?_, ?_, ?_⟩
      · have hszPrev := tendsto_vScale_sz_sub_sb0 hd pf π ⟨k, by omega⟩ hS3 hsb
        have hcomb : Tendsto (fun γ =>
            γ ^ pathUnit d * fRat hd pf ⟨k + 1, hk⟩ γ +
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sz ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 (1 * fLim hd pf ⟨k + 1, hk⟩ +
              1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) +
              (1 - 1) * L_sb)) :=
          (((tendsto_pow_one_left _).mul (tendsto_fRat hd pf ⟨k + 1, hk⟩)).add
            ((tendsto_pow_one_left _).mul hszPrev)).add
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb)
        have hval : 1 * fLim hd pf ⟨k + 1, hk⟩ +
            1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) +
            (1 - 1) * L_sb = Lsz := by dsimp [Lsz]; ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have e0 := vScale_eq_qScale hd pf π (.sc ⟨k + 1, hk⟩) h0 h1
        have er := vScale_eq_qScale hd pf π (.sr0 ⟨k + 1, hk⟩) h0 h1
        rw [hsc, qScale_eq] at e0
        rw [(hS3 ⟨k + 1, hk⟩).1, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sc ⟨k + 1, hk⟩) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel] at e0 er
        rw [e0, er, div_scaleDen_sr0_false hd pf ⟨k + 1, hk⟩ h0]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hp2]; ring
      · have h1 := fLim_ge_one hd pf ⟨k + 1, hk⟩
        have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j :=
          Finset.sum_nonneg (fun j _ => by have := fLim_ge_one hd pf j; linarith)
        dsimp [Lsz]; linarith
      · have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) ⊆
            Finset.univ.filter (fun j : Fin d => j.1 < k + 1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j ≤
            fLim hd pf ⟨k + 1, hk⟩ - 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)).trans
            (sum_fLim_lt hd pf ⟨k + 1, hk⟩)
        have hmono := fLim_mono hd pf (i := ⟨k + 1, hk⟩) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
        have hge1 := fLim_ge_one hd pf ⟨k + 1, hk⟩
        dsimp [Lsz]; linarith
      · intro hall; exfalso; have := hall ⟨k + 1, hk⟩ le_rfl; rw [hsc] at this; cases this
      · intro _
        have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) ⊆
            Finset.univ.filter (fun j : Fin d => j.1 < k + 1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have hsplit : Finset.univ.filter (fun j : Fin d => j.1 ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k + 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 < k + 1) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        dsimp [Lsz]
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k + 1), fLim hd pf j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)
        linarith

/-- Master Lemma A.15: exact sign of deltaScale at sc_i when all S3 states choose a0! -/
lemma eventually_deltaScale_sc_of_S3_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {L_sb : ℝ}
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false)
    (hsb : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb)) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ),
      if (∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) then
        0 < deltaScale hd pf π (.sc i) γ
      else
        deltaScale hd pf π (.sc i) γ < 0 := by
  -- Compute limit of qScale (sc i) false - vScale (sb 0)
  have hq0_lim : ∃ L0 : ℝ,
      Tendsto (fun γ => qScale hd pf π (.sc i) false γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 L0) ∧
      fLim hd pf i ≤ L0 ∧ L0 ≤ 2 * fLim hd pf i - 1 := by
    cases hi0 : i.1 with
    | zero =>
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      refine ⟨fLim hd pf i, ?_, le_rfl, by have := fLim_ge_one hd pf i; linarith⟩
      have hf : Tendsto (fun γ => γ ^ pathUnit d * fRat hd pf i γ) (𝓝[<] (1 : ℝ)) (𝓝 (fLim hd pf i)) := by
        simpa using (tendsto_pow_one_left _).mul (tendsto_fRat hd pf i)
      have haff := tendsto_sub_of_affine (m := 3 * pathUnit d) hf hsb
      refine haff.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      rw [qScale_eq]
      have er := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
      have em := vScale_eq_qScale hd pf π .szm1 h0 h1
      rw [(hS3 i).1, qScale_eq] at er
      rw [qScale_eq] at em
      have hz0 : blockDiscRew hd pf (.sc i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hzm : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
        cases π .szm1 <;> rfl)
      simp only [hz0, hzm, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, ite_false, one_mul, prevSz, hi0, lt_self_iff_false, dite_false] at er em ⊢
      rw [er, em, div_scaleDen_sr0_false hd pf i h0]
      have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hp3]; ring
    | succ k =>
      let L0 : ℝ := fLim hd pf i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j
      refine ⟨L0, ?_, ?_, ?_⟩
      · have hszPrev := tendsto_vScale_sz_sub_sb0 hd pf π ⟨k, by omega⟩ hS3 hsb
        have hcomb : Tendsto (fun γ =>
            γ ^ pathUnit d * fRat hd pf i γ +
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sz ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 (1 * fLim hd pf i +
              1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) +
              (1 - 1) * L_sb)) :=
          (((tendsto_pow_one_left _).mul (tendsto_fRat hd pf i)).add
            ((tendsto_pow_one_left _).mul hszPrev)).add
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb)
        have hval : 1 * fLim hd pf i +
            1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) +
            (1 - 1) * L_sb = L0 := by dsimp [L0]; ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        rw [qScale_eq]
        have er := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
        rw [(hS3 i).1, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sc i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, hi0, Nat.zero_lt_succ, dite_true,
          Nat.add_sub_cancel] at er ⊢
        rw [er, div_scaleDen_sr0_false hd pf i h0]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hp2]; ring
      · have : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j :=
          Finset.sum_nonneg (fun j _ => by have := fLim_ge_one hd pf j; linarith)
        dsimp [L0]; linarith
      · have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) ⊆
            Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j ≤
            fLim hd pf i - 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)).trans
            (sum_fLim_lt hd pf i)
        dsimp [L0]; linarith
  -- Compute limit of qScale (sc i) true - vScale (sb 0)
  have hq1_lim : ∃ L1 : ℝ,
      Tendsto (fun γ => qScale hd pf π (.sc i) true γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ)) (𝓝 L1) ∧
      ((∀ j : Fin d, j.1 < i.1 → π (.sc j) = true) → L1 = 4 * fLim hd pf ⟨d - 1, by omega⟩) ∧
      ((∃ j : Fin d, j.1 < i.1 ∧ π (.sc j) = false) → L1 ≤ fLim hd pf i - 1) := by
    cases hi0 : i.1 with
    | zero =>
      refine ⟨4 * fLim hd pf ⟨d - 1, by omega⟩, ?_, fun _ => rfl, ?_⟩
      · have hf : Tendsto (fun γ => γ ^ (2 * pathUnit d) * (4 * fRat hd pf ⟨d - 1, by omega⟩ γ))
            (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
          simpa using (tendsto_pow_one_left _).mul ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
        have haff := tendsto_sub_of_affine (m := 3 * pathUnit d) hf hsb
        refine haff.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        rw [qScale_eq]
        have er := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
        have em := vScale_eq_qScale hd pf π .scm1 h0 h1
        rw [(hS3 i).2.1, qScale_eq] at er
        rw [qScale_eq] at em
        have hz0 : blockDiscRew hd pf (.sc i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hz1 : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, ite_false, one_mul, prevSc, hi0, lt_self_iff_false, dite_false] at er em ⊢
        rw [er, em, div_scaleDen_scm1 hd pf (π .scm1) h0]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hp2, hp3]; ring
      · rintro ⟨j, hjlt, _⟩; omega
    | succ k =>
      obtain ⟨LcPrev, hPrevLim, _, _, hPrevAll, hPrevEx⟩ :=
        tendsto_vScale_sc_sub_sb0 hd pf π hS3 hsb k (by omega)
      refine ⟨LcPrev, ?_, ?_, ?_⟩
      · have haff : Tendsto (fun γ =>
            γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ (2 * pathUnit d) - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (1 * LcPrev + (1 - 1) * L_sb)) :=
          ((tendsto_pow_one_left _).mul hPrevLim).add (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb)
        have hval : 1 * LcPrev + (1 - 1) * L_sb = LcPrev := by ring
        rw [hval] at haff
        refine haff.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        rw [qScale_eq]
        have er := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
        rw [(hS3 i).2.1, qScale_eq] at er
        have hz0 : blockDiscRew hd pf (.sc i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hz1 : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz0, hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSc, hi0, Nat.zero_lt_succ, dite_true,
          Nat.add_sub_cancel] at er ⊢
        rw [er]
        have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
        rw [hp2]; ring
      · intro hall; exact hPrevAll (fun j hj => hall j (by omega))
      · rintro ⟨j, hjlt, hjf⟩
        have h1 := hPrevEx ⟨j, by omega, hjf⟩
        have hsame : Finset.univ.filter (fun u : Fin d => u.1 ≤ k) =
            Finset.univ.filter (fun u : Fin d => u.1 < i.1) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsame] at h1
        exact h1.trans (sum_fLim_lt hd pf i)
  obtain ⟨L0, hL0_lim, hL0_ge, hL0_le⟩ := hq0_lim
  obtain ⟨L1, hL1_lim, hL1_all, hL1_ex⟩ := hq1_lim
  have hdiff : Tendsto (deltaScale hd pf π (.sc i)) (𝓝[<] (1 : ℝ)) (𝓝 (L1 - L0)) := by
    refine (hL1_lim.sub hL0_lim).congr' (Eventually.of_forall (fun γ => ?_))
    unfold deltaScale; ring
  by_cases hall : ∀ j : Fin d, j.1 < i.1 → π (.sc j) = true
  · have hL1 := hL1_all hall
    have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
    have hge1 := fLim_ge_one hd pf i
    filter_upwards [eventually_pos_of_tendsto_pos hdiff (by linarith)] with γ hγ
    split_ifs
    exact hγ
  · have hex : ∃ j : Fin d, j.1 < i.1 ∧ π (.sc j) = false := by
      by_contra hno; push Not at hno
      apply hall; intro j hj
      cases hcj : π (.sc j)
      · exact absurd hcj (hno j hj)
      · rfl
    have hL1 := hL1_ex hex
    filter_upwards [eventually_neg_of_tendsto_neg hdiff (by linarith)] with γ hγ
    split_ifs
    exact hγ

/-- Ladder helper for s / s1 / s2 / s3 when s4 = false and s5 = false. -/
lemma deltaScale_s_ladder {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hs4 : π (.s4 i) = false) (hs5 : π (.s5 i) = false) :
    deltaScale hd pf π (.s3 i) γ = γ ^ pathUnit d * rTerm hd pf i γ ∧
    (π (.s3 i) = true → deltaScale hd pf π (.s2 i) γ = γ ^ (2 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.s3 i) = false → deltaScale hd pf π (.s2 i) γ = 0) ∧
    (π (.s2 i) = true → π (.s3 i) = true → deltaScale hd pf π (.s1 i) γ = γ ^ (3 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.s2 i) = false → deltaScale hd pf π (.s1 i) γ = 0) ∧
    (π (.s1 i) = true → π (.s2 i) = true → π (.s3 i) = true →
      deltaScale hd pf π (.s i) γ = γ ^ (4 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.s1 i) = false → deltaScale hd pf π (.s i) γ = 0) := by
  have h45 : vScale hd pf π (.s4 i) γ = rTerm hd pf i γ + γ ^ (2 * pathUnit d) * vScale hd pf π (nextS i) γ := by
    have e4 := vScale_eq_qScale hd pf π (.s4 i) hγ0 hγ1
    have e5 := vScale_eq_qScale hd pf π (.s5 i) hγ0 hγ1
    rw [hs4, qScale_eq] at e4
    rw [hs5, qScale_eq] at e5
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at e4 e5
    rw [e4, e5]
    have hR := div_scaleDen_s4_false hd pf i hγ0
    rw [add_div, mul_div_assoc] at hR
    have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
    rw [← hR, hp2]; ring
  have hzs : ∀ a, blockDiscRew hd pf (.s i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs1 : ∀ a, blockDiscRew hd pf (.s1 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs2 : ∀ a, blockDiscRew hd pf (.s2 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs3 : ∀ a, blockDiscRew hd pf (.s3 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * γ ^ (2 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * γ ^ (3 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp5 : γ ^ (5 * pathUnit d) = γ ^ pathUnit d * γ ^ (4 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp6 : γ ^ (6 * pathUnit d) = γ ^ pathUnit d * γ ^ (5 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, h45, hp3]; ring
  · intro hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
    rw [hs3, qScale_eq] at e3
    simp only [hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, h45] at e3 ⊢
    rw [e3, hp2, hp4, hp3, hp2]; ring
  · intro hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
    rw [hs3, qScale_eq] at e3
    simp only [hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e3 ⊢
    rw [e3, hp4]; ring
  · intro hs2 hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e2 := vScale_eq_qScale hd pf π (.s2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
    rw [hs2, qScale_eq] at e2; rw [hs3, qScale_eq] at e3
    simp only [hzs1, hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul, h45] at e2 e3 ⊢
    rw [e2, e3, hp5, hp4, hp3, hp2]; ring
  · intro hs2
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e2 := vScale_eq_qScale hd pf π (.s2 i) hγ0 hγ1
    rw [hs2, qScale_eq] at e2
    simp only [hzs1, hzs2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e2 ⊢
    rw [e2, hp5]; ring
  · intro hs1 hs2 hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e1 := vScale_eq_qScale hd pf π (.s1 i) hγ0 hγ1
    have e2 := vScale_eq_qScale hd pf π (.s2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
    rw [hs1, qScale_eq] at e1; rw [hs2, qScale_eq] at e2; rw [hs3, qScale_eq] at e3
    simp only [hzs, hzs1, hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul, h45] at e1 e2 e3 ⊢
    rw [e1, e2, e3, hp6, hp5, hp4, hp3, hp2]; ring
  · intro hs1
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e1 := vScale_eq_qScale hd pf π (.s1 i) hγ0 hγ1
    rw [hs1, qScale_eq] at e1
    simp only [hzs, hzs1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e1 ⊢
    rw [e1, hp6]; ring

/-- Ladder helper for sb / sb1 / sb2 / sb3 when sb4 = false. -/
lemma deltaScale_sb_ladder {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsb4 : π (.sb4 i) = false) :
    deltaScale hd pf π (.sb3 i) γ = γ ^ pathUnit d * rTerm hd pf i γ ∧
    (π (.sb3 i) = true → deltaScale hd pf π (.sb2 i) γ = γ ^ (2 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.sb3 i) = false → deltaScale hd pf π (.sb2 i) γ = 0) ∧
    (π (.sb2 i) = true → π (.sb3 i) = true → deltaScale hd pf π (.sb1 i) γ = γ ^ (3 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.sb2 i) = false → deltaScale hd pf π (.sb1 i) γ = 0) ∧
    (π (.sb1 i) = true → π (.sb2 i) = true → π (.sb3 i) = true →
      deltaScale hd pf π (.sb i) γ = γ ^ (4 * pathUnit d) * rTerm hd pf i γ) ∧
    (π (.sb1 i) = false → deltaScale hd pf π (.sb i) γ = 0) := by
  have h4 : vScale hd pf π (.sb4 i) γ = rTerm hd pf i γ + γ ^ (2 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
    have e4 := vScale_eq_qScale hd pf π (.sb4 i) hγ0 hγ1
    rw [hsb4, qScale_eq] at e4
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true] at e4
    rw [e4, div_scaleDen_sb4_false hd pf i hγ0]
  have hzs : ∀ a, blockDiscRew hd pf (.sb i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs1 : ∀ a, blockDiscRew hd pf (.sb1 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs2 : ∀ a, blockDiscRew hd pf (.sb2 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hzs3 : ∀ a, blockDiscRew hd pf (.sb3 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
  have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * γ ^ (2 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * γ ^ (3 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp5 : γ ^ (5 * pathUnit d) = γ ^ pathUnit d * γ ^ (4 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp6 : γ ^ (6 * pathUnit d) = γ ^ pathUnit d * γ ^ (5 * pathUnit d) := by rw [← pow_add]; congr 1; ring
  have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold deltaScale; rw [qScale_eq, qScale_eq]
    simp only [hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, h4, hp3]; ring
  · intro hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) hγ0 hγ1
    rw [hs3, qScale_eq] at e3
    simp only [hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul, h4] at e3 ⊢
    rw [e3, hp2, hp4, hp3, hp2]; ring
  · intro hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) hγ0 hγ1
    rw [hs3, qScale_eq] at e3
    simp only [hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e3 ⊢
    rw [e3, hp4]; ring
  · intro hs2 hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) hγ0 hγ1
    rw [hs2, qScale_eq] at e2; rw [hs3, qScale_eq] at e3
    simp only [hzs1, hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul, h4] at e2 e3 ⊢
    rw [e2, e3, hp5, hp4, hp3, hp2]; ring
  · intro hs2
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) hγ0 hγ1
    rw [hs2, qScale_eq] at e2
    simp only [hzs1, hzs2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e2 ⊢
    rw [e2, hp5]; ring
  · intro hs1 hs2 hs3
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e1 := vScale_eq_qScale hd pf π (.sb1 i) hγ0 hγ1
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) hγ0 hγ1
    rw [hs1, qScale_eq] at e1; rw [hs2, qScale_eq] at e2; rw [hs3, qScale_eq] at e3
    simp only [hzs, hzs1, hzs2, hzs3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul, h4] at e1 e2 e3 ⊢
    rw [e1, e2, e3, hp6, hp5, hp4, hp3, hp2]; ring
  · intro hs1
    unfold deltaScale; rw [qScale_eq, qScale_eq]
    have e1 := vScale_eq_qScale hd pf π (.sb1 i) hγ0 hγ1
    rw [hs1, qScale_eq] at e1
    simp only [hzs, hzs1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e1 ⊢
    rw [e1, hp6]; ring

/-- Bounds on qScale u false - vScale (sb 0) for u ∈ {sb4 i, sr0 i, sr1 i, sr2 i} when S3 = false (eq. A.8). -/
lemma tendsto_S3_sb4_a0_bounds {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {L_sb : ℝ}
    (hS3 : ∀ j : Fin d, π (.sr0 j) = false ∧ π (.sr1 j) = false ∧ π (.sr2 j) = false)
    (hsb0 : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb))
    (hsb_next : Tendsto (vScale hd pf π (nextSb i)) (𝓝[<] (1 : ℝ)) (𝓝 L_sb)) :
    (Tendsto (fun γ => qScale hd pf π (.sb4 i) false γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
    (∃ L0, Tendsto (fun γ => qScale hd pf π (.sr0 i) false γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L0) ∧ 0 ≤ L0 ∧ L0 ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩) ∧
    (∃ L1, Tendsto (fun γ => qScale hd pf π (.sr1 i) false γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L1) ∧ 0 ≤ L1 ∧ L1 ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩) ∧
    (∃ L2, Tendsto (fun γ => qScale hd pf π (.sr2 i) false γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ)
      (𝓝[<] (1 : ℝ)) (𝓝 L2) ∧ 0 ≤ L2 ∧ L2 ≤ 4 * fLim hd pf ⟨d - 1, by omega⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomb : Tendsto (fun γ => rTerm hd pf i γ + γ ^ (2 * pathUnit d) * vScale hd pf π (nextSb i) γ -
        vScale hd pf π (.sb ⟨0, by omega⟩) γ) (𝓝[<] (1 : ℝ)) (𝓝 (0 + 1 * L_sb - L_sb)) :=
      ((tendsto_rTerm_zero hd pf i).add ((tendsto_pow_one_left _).mul hsb_next)).sub hsb0
    have h0 : 0 + 1 * L_sb - L_sb = 0 := by ring
    rw [h0] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
    rw [qScale_eq]
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true]
    rw [div_scaleDen_sb4_false hd pf i h0]
  · cases hi0 : i.1 with
    | zero =>
      refine ⟨fLim hd pf i, ?_, by have := fLim_ge_one hd pf i; linarith,
        by have := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by omega); have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith⟩
      have haff := tendsto_sub_of_affine (m := 2 * pathUnit d) (tendsto_fRat hd pf i) hsb0
      refine haff.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      rw [qScale_eq]
      have em := vScale_eq_qScale hd pf π .szm1 h0 h1
      rw [qScale_eq] at em
      have hzm : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
        cases π .szm1 <;> rfl)
      simp only [hzm, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, ite_false, one_mul, prevSz, hi0, lt_self_iff_false, dite_false] at em ⊢
      rw [em, div_scaleDen_sr0_false hd pf i h0]
      have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
      rw [hp2]; ring
    | succ k =>
      let L0 : ℝ := fLim hd pf i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j
      refine ⟨L0, ?_, ?_, ?_⟩
      · have hsz := tendsto_vScale_sz_sub_sb0 hd pf π ⟨k, by omega⟩ hS3 hsb0
        have hcomb : Tendsto (fun γ =>
            fRat hd pf i γ +
            γ ^ pathUnit d * (vScale hd pf π (.sz ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 (fLim hd pf i + 1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) + (1 - 1) * L_sb)) :=
          ((tendsto_fRat hd pf i).add ((tendsto_pow_one_left _).mul hsz)).add
            (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
        have hval : fLim hd pf i +
            1 * (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j) +
            (1 - 1) * L_sb = L0 := by dsimp [L0]; ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, _⟩
        rw [qScale_eq]
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true,
          one_mul, prevSz, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
        rw [div_scaleDen_sr0_false hd pf i h0]; ring
      · have h1 := fLim_ge_one hd pf i
        have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j :=
          Finset.sum_nonneg (fun j _ => by have := fLim_ge_one hd pf j; linarith)
        dsimp [L0]; linarith
      · have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) ⊆
            Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)).trans (sum_fLim_lt hd pf i)
        have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
        have hge1 := fLim_ge_one hd pf i
        dsimp [L0]; linarith
  · cases hi0 : i.1 with
    | zero =>
      refine ⟨4 * fLim hd pf ⟨d - 1, by omega⟩, ?_, by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith, le_rfl⟩
      have hf : Tendsto (fun γ => γ ^ pathUnit d * (4 * fRat hd pf ⟨d - 1, by omega⟩ γ))
          (𝓝[<] (1 : ℝ)) (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
        simpa using (tendsto_pow_one_left _).mul ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
      have haff := tendsto_sub_of_affine (m := 2 * pathUnit d) hf hsb0
      refine haff.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      rw [qScale_eq]
      have em := vScale_eq_qScale hd pf π .scm1 h0 h1
      rw [qScale_eq] at em
      have hz1 : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, ite_false, one_mul, prevSc, hi0, lt_self_iff_false, dite_false] at em ⊢
      rw [em, div_scaleDen_scm1 hd pf (π .scm1) h0]
      have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
      rw [hp2]; ring
    | succ k =>
      obtain ⟨Lc, hLc, hLc0, hLc4, _, _⟩ := tendsto_vScale_sc_sub_sb0 hd pf π hS3 hsb0 k (by omega)
      refine ⟨Lc, ?_, hLc0, hLc4⟩
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.sc ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
          (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (1 * Lc + (1 - 1) * L_sb)) :=
        ((tendsto_pow_one_left _).mul hLc).add (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
      have hval : 1 * Lc + (1 - 1) * L_sb = Lc := by ring
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ _
      rw [qScale_eq]
      have hz1 : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul, prevSc, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
      ring
  · cases hi0 : i.1 with
    | zero =>
      refine ⟨0, ?_, le_rfl, by have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith⟩
      have haff := tendsto_sub_of_affine (m := 2 * pathUnit d) (tendsto_const_nhds (x := (0 : ℝ))) hsb0
      refine haff.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      rw [qScale_eq]
      have em := vScale_eq_qScale hd pf π .szm1 h0 h1
      rw [qScale_eq] at em
      have hz2 : blockDiscRew hd pf (.sr2 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      have hzm : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
        cases π .szm1 <;> rfl)
      simp only [hz2, hzm, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, ite_false, one_mul, prevSz, hi0, lt_self_iff_false, dite_false] at em ⊢
      rw [em]
      have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
      rw [hp2]; ring
    | succ k =>
      let L2 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false), fLim hd pf j
      refine ⟨L2, ?_, ?_, ?_⟩
      · have hsz := tendsto_vScale_sz_sub_sb0 hd pf π ⟨k, by omega⟩ hS3 hsb0
        have hcomb : Tendsto (fun γ =>
            γ ^ pathUnit d * (vScale hd pf π (.sz ⟨k, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) +
            (γ ^ pathUnit d - 1) * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
            (𝓝[<] (1 : ℝ)) (𝓝 (1 * L2 + (1 - 1) * L_sb)) :=
          ((tendsto_pow_one_left _).mul hsz).add (((tendsto_pow_one_left _).sub tendsto_const_nhds).mul hsb0)
        have hval : 1 * L2 + (1 - 1) * L_sb = L2 := by ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ _
        rw [qScale_eq]
        have hz2 : blockDiscRew hd pf (.sr2 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
        ring
      · exact Finset.sum_nonneg (fun j _ => by have := fLim_ge_one hd pf j; linarith)
      · have hsub : Finset.univ.filter (fun j : Fin d => j.1 ≤ k ∧ π (.sz j) = false) ⊆
            Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by have := fLim_ge_one hd pf j; linarith)).trans (sum_fLim_lt hd pf i)
        have hmono := fLim_mono hd pf (i := i) (j := ⟨d - 1, by omega⟩) (by dsimp; omega)
        have hge1 := fLim_ge_one hd pf i
        dsimp [L2]; linarith

end RefuteHowardQuarter
