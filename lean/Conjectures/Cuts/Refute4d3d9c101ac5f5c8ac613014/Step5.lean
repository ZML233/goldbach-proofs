import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterCore
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.CounterHelpers
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps12
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Step2
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.Steps345

namespace RefuteHowardQuarter

open Finset Filter Topology

lemma gLim_ge_zero {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    gLim hd pf ⟨0, by omega⟩ ≤ gLim hd pf i := by
  have hind : ∀ k (hk : k < d), gLim hd pf ⟨0, by omega⟩ ≤ gLim hd pf ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := gLim_step hd pf k hk
      have h0 : 0 < gLim hd pf ⟨0, by omega⟩ := by
        have := gLim_zero_ge hd pf; have := fLim_ge_one hd pf ⟨d - 1, by omega⟩; linarith
      linarith
  exact hind i.1 i.2

private def step5CExp {d : ℕ} (i : Fin d) : ℕ := if i.1 + 1 < d then 6 else 7

private noncomputable def step5Dsb {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) (i : Fin d) (γ : ℝ) : ℝ :=
  γ ^ pathUnit d * deltaScale hd pf (piStep4 b hb) (.s i) γ -
  8 * fRat hd pf ⟨d - 1, by omega⟩ γ * (1 - γ ^ (step5CExp i * pathUnit d))

private lemma step5_setup {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    let π := piStep4 b hb
    let b' := bitSucc b hb
    (Tendsto (vScale hd pf π .sd) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b'))) ∧
    (∀ i : Fin d, Tendsto (vScale hd pf π (.s i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b'))) ∧
    (∀ i : Fin d, Tendsto (vScale hd pf π (nextS i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b'))) ∧
    (∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      deltaScale hd pf π (.s i) γ = (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) ∧
      qScale hd pf π (.s i) false γ = γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ ∧
      qScale hd pf π (.s i) true γ = vScale hd pf π (.s i) γ ∧
      vScale hd pf π (.s i) γ - γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ = deltaScale hd pf π (.s i) γ) ∧
    (∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        γ ^ (4 * pathUnit d) * (γ ^ pathUnit d * vScale hd pf π (.s i) γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ)) ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π .sbd γ = γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ) ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π .sd γ = γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ) := by
  let π := piStep4 b hb
  let b' := bitSucc b hb
  have hs_step : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.s i) γ =
        (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
        γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
    intro i γ h0 h1
    apply vScale_s_step hd pf π i h0 h1
    cases hbi' : bitSucc b hb i with
    | false => exact Or.inl hbi'
    | true => exact Or.inr ⟨hbi', hbi', rfl, rfl, rfl, rfl⟩
  obtain ⟨hsd_lim, hs_lim⟩ := tendsto_vScale_s_cycle hd pf π b' rfl hs_step
  have hnextS_lim : ∀ i : Fin d, Tendsto (vScale hd pf π (nextS i)) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b')) := by
    intro i; unfold nextS; split_ifs with h
    · exact hs_lim ⟨i.1 + 1, h⟩
    · exact hsd_lim
  -- Eq. A.27: exact formulas for qScale (s i), vScale (s i), and deltaScale (s i)
  have hA27 : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      deltaScale hd pf π (.s i) γ = (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) ∧
      qScale hd pf π (.s i) false γ = γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ ∧
      qScale hd pf π (.s i) true γ = vScale hd pf π (.s i) γ ∧
      vScale hd pf π (.s i) γ - γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ = deltaScale hd pf π (.s i) γ := by
    intro i γ h0 h1
    have hq0 : qScale hd pf π (.s i) false γ = γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
      rw [qScale_eq]
      have hz : blockDiscRew hd pf (.s i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
    have hdel : deltaScale hd pf π (.s i) γ = (if b' i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) := by
      cases hbi' : bitSucc b hb i with
      | false =>
        simp only [b', hbi', Bool.false_eq_true, ite_false]
        exact (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.2 hbi'
      | true =>
        simp only [b', hbi', ite_true]
        exact (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.1 hbi' rfl rfl
    have hvsub : vScale hd pf π (.s i) γ - γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ =
        deltaScale hd pf π (.s i) γ := by
      rw [hs_step i h0 h1, hdel]; ring
    have hq1 : qScale hd pf π (.s i) true γ = vScale hd pf π (.s i) γ := by
      unfold deltaScale at hvsub; rw [← hq0] at hvsub; linarith
    exact ⟨hdel, hq0, hq1, hvsub⟩
  -- Eq. A.28: exact formula for vScale (sb i) and vScale sbd
  have hA28 : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π (.sb i) γ =
        γ ^ (4 * pathUnit d) * (γ ^ pathUnit d * vScale hd pf π (.s i) γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ) := by
    intro i γ h0 h1
    have e0 := vScale_eq_qScale hd pf π (.sb i) h0 h1
    have e1 := vScale_eq_qScale hd pf π (.sb1 i) h0 h1
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) h0 h1
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) h0 h1
    have e4 := vScale_eq_qScale hd pf π (.sb4 i) h0 h1
    change vScale hd pf π (.sb i) γ = qScale hd pf π (.sb i) true γ at e0
    change vScale hd pf π (.sb1 i) γ = qScale hd pf π (.sb1 i) true γ at e1
    change vScale hd pf π (.sb2 i) γ = qScale hd pf π (.sb2 i) true γ at e2
    change vScale hd pf π (.sb3 i) γ = qScale hd pf π (.sb3 i) true γ at e3
    change vScale hd pf π (.sb4 i) γ = qScale hd pf π (.sb4 i) true γ at e4
    rw [qScale_eq] at e0 e1 e2 e3 e4
    have hz0 : blockDiscRew hd pf (.sb i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz1 : blockDiscRew hd pf (.sb1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz2 : blockDiscRew hd pf (.sb2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz3 : blockDiscRew hd pf (.sb3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp only [hz0, hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul] at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4, div_scaleDen_sb4_true hd pf i h0]
    have hp4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [hp4]; ring
  have hsbd_eq : ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π .sbd γ = γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ := by
    intro γ h0 h1
    have e := vScale_eq_qScale hd pf π .sbd h0 h1
    rw [qScale_eq] at e
    have hz : blockDiscRew hd pf .sbd (π .sbd) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases π .sbd <;> rfl)
    simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_false, one_mul] at e
    exact e
  have hsd_eq : ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      vScale hd pf π .sd γ = γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ := by
    intro γ h0 h1
    have e := vScale_eq_qScale hd pf π .sd h0 h1
    change vScale hd pf π .sd γ = qScale hd pf π .sd true γ at e
    rw [qScale_eq] at e
    have hz : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_true, one_mul] at e
    exact e
  exact ⟨hsd_lim, hs_lim, hnextS_lim, hA27, hA28, hsbd_eq, hsd_eq⟩

private lemma step5_sb_lemmas {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    let π := piStep4 b hb
    let b' := bitSucc b hb
    (∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      deltaScale hd pf π (.sb3 i) γ = γ ^ pathUnit d * step5Dsb hd pf b hb i γ ∧
      deltaScale hd pf π (.sb2 i) γ = γ ^ (2 * pathUnit d) * step5Dsb hd pf b hb i γ ∧
      deltaScale hd pf π (.sb1 i) γ = γ ^ (3 * pathUnit d) * step5Dsb hd pf b hb i γ ∧
      deltaScale hd pf π (.sb i) γ = γ ^ (4 * pathUnit d) * step5Dsb hd pf b hb i γ ∧
      deltaScale hd pf π (.sb4 i) γ = step5Dsb hd pf b hb i γ - rTerm hd pf i γ) ∧
    (∀ i : Fin d, ∀ᶠ γ in 𝓝[<] (1 : ℝ),
      if b' i then 0 < step5Dsb hd pf b hb i γ else step5Dsb hd pf b hb i γ < 0) := by
  let π := piStep4 b hb
  let b' := bitSucc b hb
  obtain ⟨_, _, _, hA27, hA28, hsbd_eq, hsd_eq⟩ := step5_setup hd pf b hb
  -- Eq. A.29: unified formula for delta at sb, sb1, sb2, sb3, and sb4!
  let cExp (i : Fin d) : ℕ := step5CExp i
  let Dsb (i : Fin d) (γ : ℝ) : ℝ := step5Dsb hd pf b hb i γ
  have hA29 : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 →
      deltaScale hd pf π (.sb3 i) γ = γ ^ pathUnit d * Dsb i γ ∧
      deltaScale hd pf π (.sb2 i) γ = γ ^ (2 * pathUnit d) * Dsb i γ ∧
      deltaScale hd pf π (.sb1 i) γ = γ ^ (3 * pathUnit d) * Dsb i γ ∧
      deltaScale hd pf π (.sb i) γ = γ ^ (4 * pathUnit d) * Dsb i γ ∧
      deltaScale hd pf π (.sb4 i) γ = Dsb i γ - rTerm hd pf i γ := by
    intro i γ h0 h1
    have hnext_rel : γ ^ (2 * pathUnit d) * vScale hd pf π (nextSb i) γ =
        γ ^ (7 * pathUnit d) * vScale hd pf π (nextS i) γ -
        8 * fRat hd pf ⟨d - 1, by omega⟩ γ * γ ^ (cExp i * pathUnit d) := by
      unfold nextSb nextS cExp step5CExp
      split_ifs with h
      · rw [hA28 ⟨i.1 + 1, h⟩ h0 h1]
        have hp6 : γ ^ (2 * pathUnit d) * γ ^ (4 * pathUnit d) = γ ^ (6 * pathUnit d) := by
          rw [← pow_add]; congr 1; ring
        have hp7 : γ ^ (2 * pathUnit d) * γ ^ (4 * pathUnit d) * γ ^ pathUnit d = γ ^ (7 * pathUnit d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        calc γ ^ (2 * pathUnit d) * (γ ^ (4 * pathUnit d) * (γ ^ pathUnit d * vScale hd pf π (.s ⟨i.1 + 1, h⟩) γ -
                8 * fRat hd pf ⟨d - 1, by omega⟩ γ))
            = (γ ^ (2 * pathUnit d) * γ ^ (4 * pathUnit d) * γ ^ pathUnit d) * vScale hd pf π (.s ⟨i.1 + 1, h⟩) γ -
              8 * fRat hd pf ⟨d - 1, by omega⟩ γ * (γ ^ (2 * pathUnit d) * γ ^ (4 * pathUnit d)) := by ring
          _ = γ ^ (7 * pathUnit d) * vScale hd pf π (.s ⟨i.1 + 1, h⟩) γ -
              8 * fRat hd pf ⟨d - 1, by omega⟩ γ * γ ^ (6 * pathUnit d) := by rw [hp7, hp6]
      · rw [hsbd_eq h0 h1, hA28 ⟨0, by omega⟩ h0 h1, hsd_eq h0 h1]
        have hp7 : γ ^ (2 * pathUnit d) * (γ ^ pathUnit d * γ ^ (4 * pathUnit d)) = γ ^ (7 * pathUnit d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        calc γ ^ (2 * pathUnit d) * (γ ^ pathUnit d * (γ ^ (4 * pathUnit d) *
                (γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ)))
            = (γ ^ (2 * pathUnit d) * (γ ^ pathUnit d * γ ^ (4 * pathUnit d))) *
                (γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ) -
              8 * fRat hd pf ⟨d - 1, by omega⟩ γ * (γ ^ (2 * pathUnit d) * (γ ^ pathUnit d * γ ^ (4 * pathUnit d))) := by ring
          _ = γ ^ (7 * pathUnit d) * (γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ) -
              8 * fRat hd pf ⟨d - 1, by omega⟩ γ * γ ^ (7 * pathUnit d) := by rw [hp7]
    have h4val : vScale hd pf π (.sb4 i) γ =
        γ ^ pathUnit d * vScale hd pf π (.s i) γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ := by
      have e4 := vScale_eq_qScale hd pf π (.sb4 i) h0 h1
      change vScale hd pf π (.sb4 i) γ = qScale hd pf π (.sb4 i) true γ at e4
      rw [qScale_eq] at e4
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at e4
      rw [e4, div_scaleDen_sb4_true hd pf i h0]; ring
    have hDsb_eq : vScale hd pf π (.sb4 i) γ - γ ^ (2 * pathUnit d) * vScale hd pf π (nextSb i) γ = Dsb i γ := by
      rw [h4val, hnext_rel]
      have hsub := (hA27 i h0 h1).2.2.2
      have hp7 : γ ^ (7 * pathUnit d) = γ ^ pathUnit d * γ ^ (6 * pathUnit d) := by
        rw [← pow_add]; congr 1; ring
      dsimp [Dsb, step5Dsb]
      rw [← hsub, hp7]; ring
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) h0 h1
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) h0 h1
    have e1 := vScale_eq_qScale hd pf π (.sb1 i) h0 h1
    change vScale hd pf π (.sb3 i) γ = qScale hd pf π (.sb3 i) true γ at e3
    change vScale hd pf π (.sb2 i) γ = qScale hd pf π (.sb2 i) true γ at e2
    change vScale hd pf π (.sb1 i) γ = qScale hd pf π (.sb1 i) true γ at e1
    rw [qScale_eq] at e1 e2 e3
    have hzb : ∀ a, blockDiscRew hd pf (.sb i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
    have hzb1 : ∀ a, blockDiscRew hd pf (.sb1 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
    have hzb2 : ∀ a, blockDiscRew hd pf (.sb2 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
    have hzb3 : ∀ a, blockDiscRew hd pf (.sb3 i) a γ = 0 := fun a => blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases a <;> rfl)
    simp only [hzb1, hzb2, hzb3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul] at e1 e2 e3
    have hp2 : γ ^ (2 * pathUnit d) = γ ^ pathUnit d * γ ^ pathUnit d := by rw [← pow_add]; congr 1; ring
    have hp3 : γ ^ (3 * pathUnit d) = γ ^ pathUnit d * γ ^ (2 * pathUnit d) := by rw [← pow_add]; congr 1; ring
    have hp4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * γ ^ (3 * pathUnit d) := by rw [← pow_add]; congr 1; ring
    have hp5 : γ ^ (5 * pathUnit d) = γ ^ pathUnit d * γ ^ (4 * pathUnit d) := by rw [← pow_add]; congr 1; ring
    have hp6 : γ ^ (6 * pathUnit d) = γ ^ pathUnit d * γ ^ (5 * pathUnit d) := by rw [← pow_add]; congr 1; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold deltaScale; rw [qScale_eq, qScale_eq]
      simp only [hzb3, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [← hDsb_eq, hp3]; ring
    · unfold deltaScale; rw [qScale_eq, qScale_eq]
      simp only [hzb2, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [e3, ← hDsb_eq, hp4, hp3, hp2]; ring
    · unfold deltaScale; rw [qScale_eq, qScale_eq]
      simp only [hzb1, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [e2, e3, ← hDsb_eq, hp5, hp4, hp3, hp2]; ring
    · unfold deltaScale; rw [qScale_eq, qScale_eq]
      simp only [hzb, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul]
      rw [e1, e2, e3, ← hDsb_eq, hp6, hp5, hp4, hp3, hp2]; ring
    · unfold deltaScale; rw [qScale_eq, qScale_eq]
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [div_scaleDen_sb4_true hd pf i h0, div_scaleDen_sb4_false hd pf i h0]
      linarith [h4val, hDsb_eq]
  -- Sign of Dsb i γ: positive if b' i = true, negative if b' i = false!
  have hDsb_sign : ∀ i : Fin d,
      ∀ᶠ γ in 𝓝[<] (1 : ℝ), if b' i then 0 < Dsb i γ else Dsb i γ < 0 := by
    intro i
    cases hbi' : bitSucc b hb i with
    | false =>
      simp only [b', hbi', Bool.false_eq_true, ite_false]
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨d - 1, by omega⟩,
        eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hFd hF0
      have hdel := (hA27 i h0 h1).1
      simp only [hbi', Bool.false_eq_true, ite_false] at hdel
      have hfpos : 0 < fRat hd pf ⟨d - 1, by omega⟩ γ := div_pos hFd hF0
      have hcpos : 0 < cExp i * pathUnit d := by
        have := pathUnit_ge_four hd; dsimp [cExp, step5CExp]; split_ifs <;> omega
      have h1sub : 0 < 1 - γ ^ (cExp i * pathUnit d) := by
        have : γ ^ (cExp i * pathUnit d) < 1 := pow_lt_one₀ h0.le h1 (by omega : cExp i * pathUnit d ≠ 0)
        linarith
      dsimp [Dsb, step5Dsb]; rw [hdel, mul_zero, zero_sub]; nlinarith
    | true =>
      simp only [b', hbi', ite_true]
      have hdiv_lim : Tendsto (fun γ => Dsb i γ / (1 - γ ^ pathUnit d)) (𝓝[<] (1 : ℝ))
          (𝓝 ((24 * d + 4 : ℝ) * gLim hd pf i - 8 * (cExp i : ℝ) * fLim hd pf ⟨d - 1, by omega⟩)) := by
        have hratio := tendsto_one_sub_pow_div (a := cExp i * pathUnit d) (b := pathUnit d)
          (by have := pathUnit_ge_four hd; omega)
        have hrat_val : ((cExp i * pathUnit d : ℕ) : ℝ) / (pathUnit d : ℝ) = (cExp i : ℝ) := by
          have hL : (pathUnit d : ℝ) ≠ 0 := by have := pathUnit_ge_four hd; exact_mod_cast (by omega : pathUnit d ≠ 0)
          push_cast; field_simp [hL]
        rw [hrat_val] at hratio
        have hcomb : Tendsto (fun γ =>
            γ ^ (5 * pathUnit d) * ((24 * d + 4 : ℝ) * gRat hd pf i γ) -
            8 * fRat hd pf ⟨d - 1, by omega⟩ γ * ((1 - γ ^ (cExp i * pathUnit d)) / (1 - γ ^ pathUnit d)))
            (𝓝[<] (1 : ℝ))
            (𝓝 (1 * ((24 * d + 4 : ℝ) * gLim hd pf i) - 8 * fLim hd pf ⟨d - 1, by omega⟩ * (cExp i : ℝ))) :=
          ((tendsto_pow_one_left _).mul ((tendsto_gRat hd pf i).const_mul _)).sub
            (((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 8).mul hratio)
        have hv : 1 * ((24 * d + 4 : ℝ) * gLim hd pf i) - 8 * fLim hd pf ⟨d - 1, by omega⟩ * (cExp i : ℝ) =
            (24 * d + 4 : ℝ) * gLim hd pf i - 8 * (cExp i : ℝ) * fLim hd pf ⟨d - 1, by omega⟩ := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have hdel := (hA27 i h0 h1).1
        simp only [hbi', ite_true] at hdel
        have h1sub : 1 - γ ^ pathUnit d ≠ 0 := by
          have : γ ^ pathUnit d < 1 := pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
          linarith
        have hp5 : γ ^ pathUnit d * γ ^ (4 * pathUnit d) = γ ^ (5 * pathUnit d) := by
          rw [← pow_add]; congr 1; ring
        dsimp [Dsb, step5Dsb]
        rw [hdel, rTerm]
        field_simp [h1sub]
        rw [← hp5]; ring
      have hpos_lim : 0 < (24 * d + 4 : ℝ) * gLim hd pf i - 8 * (cExp i : ℝ) * fLim hd pf ⟨d - 1, by omega⟩ := by
        have hg1 := gLim_ge_zero hd pf i
        have hg0 := gLim_zero_ge hd pf
        have hfd := fLim_ge_one hd pf ⟨d - 1, by omega⟩
        have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hc_le : (cExp i : ℝ) ≤ 7 := by dsimp [cExp, step5CExp]; split_ifs <;> norm_num
        nlinarith
      filter_upwards [eventually_in_Ioo, eventually_pos_of_tendsto_pos hdiv_lim hpos_lim] with γ ⟨h0, h1⟩ hq
      have h1sub : 0 < 1 - γ ^ pathUnit d := by
        have : γ ^ pathUnit d < 1 := pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
        linarith
      exact (div_pos_iff_of_pos_right h1sub).mp hq
  exact ⟨hA29, hDsb_sign⟩

private lemma step5_sr_lemmas {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    let π := piStep4 b hb
    let b' := bitSucc b hb
    (∀ i : Fin d,
      ∀ᶠ γ in 𝓝[<] (1 : ℝ),
        (if b' i then 0 < deltaScale hd pf π (.sc i) γ else deltaScale hd pf π (.sc i) γ < 0) ∧
        deltaScale hd pf π (.sz i) γ = deltaScale hd pf π (.sc i) γ) ∧
    (∀ i : Fin d,
      Tendsto (vScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sc i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sz i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i))) ∧
    Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) ∧
    Tendsto (vScale hd pf π .scm1) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 4 * fLim hd pf ⟨d - 1, by omega⟩)) ∧
    Tendsto (vScale hd pf π .szm1) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) := by
  let π := piStep4 b hb
  let b' := bitSucc b hb
  obtain ⟨_, hs_lim, hnextS_lim, hA27, hA28, _, _⟩ := step5_setup hd pf b hb
  -- Eq. A.30-A.31: exact formulas for qScale and deltaScale at sc i and sz i!
  have hA30 : ∀ (i : Fin d) {γ : ℝ}, 0 < γ → γ < 1 → evalPF pf ⟨0, by omega⟩ γ ≠ 0 →
      qScale hd pf π (.sc i) false γ =
        γ ^ pathUnit d * (qScale hd pf π (.s i) false γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ -
          fRat hd pf i γ + (1 - γ ^ pathUnit d)) ∧
      qScale hd pf π (.sc i) true γ =
        γ ^ pathUnit d * (qScale hd pf π (.s i) true γ - 8 * fRat hd pf ⟨d - 1, by omega⟩ γ -
          fRat hd pf i γ) ∧
      qScale hd pf π (.sz i) false γ = qScale hd pf π (.sc i) false γ ∧
      qScale hd pf π (.sz i) true γ = qScale hd pf π (.sc i) true γ := by
    intro i γ h0 h1 hF0
    have er0 := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
    have er1 := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
    have er2 := vScale_eq_qScale hd pf π (.sr2 i) h0 h1
    change vScale hd pf π (.sr0 i) γ = qScale hd pf π (.sr0 i) true γ at er0
    change vScale hd pf π (.sr1 i) γ = qScale hd pf π (.sr1 i) true γ at er1
    change vScale hd pf π (.sr2 i) γ = qScale hd pf π (.sr2 i) true γ at er2
    rw [qScale_eq] at er0 er1 er2
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at er0 er1 er2
    rw [div_scaleDen_sr0_true hd pf i h0 hF0] at er0
    rw [div_scaleDen_sr1_true hd pf i h0] at er1
    rw [div_scaleDen_sr2_true hd pf i h0] at er2
    have hq_s0 := (hA27 i h0 h1).2.1
    have hq_s1 : qScale hd pf π (.s i) true γ = γ ^ pathUnit d * vScale hd pf π (.s1 i) γ := by
      rw [qScale_eq]
      have hz : blockDiscRew hd pf (.s i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
    have hzc0 : blockDiscRew hd pf (.sc i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hzc1 : blockDiscRew hd pf (.sc i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hzz0 : blockDiscRew hd pf (.sz i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hzz1 : blockDiscRew hd pf (.sz i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qScale_eq]; simp only [hzc0, zero_div, zero_add, blockLen, blockLenMult, effAction,
        hasTwoActions, blockTarget, ite_true, one_mul]
      rw [er0, ← hq_s0]; ring
    · rw [qScale_eq]; simp only [hzc1, zero_div, zero_add, blockLen, blockLenMult, effAction,
        hasTwoActions, blockTarget, ite_true, one_mul]
      rw [er1, ← hq_s1]; ring
    · rw [qScale_eq, qScale_eq]; simp only [hzz0, hzc0, zero_div, zero_add, blockLen, blockLenMult,
        effAction, hasTwoActions, blockTarget, ite_true, one_mul]
    · rw [qScale_eq, qScale_eq]; simp only [hzz1, hzc1, zero_div, zero_add, blockLen, blockLenMult,
        effAction, hasTwoActions, blockTarget, ite_true, one_mul]
      rw [er1, er2]
  have hsc_sz_sign : ∀ i : Fin d,
      ∀ᶠ γ in 𝓝[<] (1 : ℝ),
        (if b' i then 0 < deltaScale hd pf π (.sc i) γ else deltaScale hd pf π (.sc i) γ < 0) ∧
        deltaScale hd pf π (.sz i) γ = deltaScale hd pf π (.sc i) γ := by
    intro i
    have hdel_eq : ∀ {γ : ℝ}, 0 < γ → γ < 1 → evalPF pf ⟨0, by omega⟩ γ ≠ 0 →
        deltaScale hd pf π (.sc i) γ = γ ^ pathUnit d * (deltaScale hd pf π (.s i) γ - (1 - γ ^ pathUnit d)) ∧
        deltaScale hd pf π (.sz i) γ = deltaScale hd pf π (.sc i) γ := by
      intro γ h0 h1 hF0
      obtain ⟨hc0, hc1, hz0, hz1⟩ := hA30 i h0 h1 hF0
      constructor
      · unfold deltaScale; rw [hc0, hc1]; ring
      · unfold deltaScale; rw [hz0, hz1]
    cases hbi' : bitSucc b hb i with
    | false =>
      simp only [b', hbi', Bool.false_eq_true, ite_false]
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      obtain ⟨hd1, hd2⟩ := hdel_eq h0 h1 (ne_of_gt hF0)
      have hs0 := (hA27 i h0 h1).1
      simp only [hbi', Bool.false_eq_true, ite_false] at hs0
      have h1sub : 0 < 1 - γ ^ pathUnit d := by
        have : γ ^ pathUnit d < 1 := pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
        linarith
      have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
      exact ⟨by rw [hd1, hs0]; nlinarith, hd2⟩
    | true =>
      simp only [b', hbi', ite_true]
      have hdiv_lim : Tendsto (fun γ => (deltaScale hd pf π (.s i) γ - (1 - γ ^ pathUnit d)) / (1 - γ ^ pathUnit d))
          (𝓝[<] (1 : ℝ)) (𝓝 ((24 * d + 4 : ℝ) * gLim hd pf i - 1)) := by
        have hcomb : Tendsto (fun γ => γ ^ (4 * pathUnit d) * ((24 * d + 4 : ℝ) * gRat hd pf i γ) - 1)
            (𝓝[<] (1 : ℝ)) (𝓝 (1 * ((24 * d + 4 : ℝ) * gLim hd pf i) - 1)) :=
          ((tendsto_pow_one_left _).mul ((tendsto_gRat hd pf i).const_mul _)).sub tendsto_const_nhds
        rw [one_mul] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have hs1 := (hA27 i h0 h1).1
        simp only [hbi', ite_true] at hs1
        have h1sub : 1 - γ ^ pathUnit d ≠ 0 := by
          have : γ ^ pathUnit d < 1 := pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
          linarith
        rw [hs1, rTerm]; field_simp [h1sub]
      have hpos_lim : 0 < (24 * d + 4 : ℝ) * gLim hd pf i - 1 := by
        have hg1 := gLim_ge_zero hd pf i
        have hg0 := gLim_zero_ge hd pf
        have hfd := fLim_ge_one hd pf ⟨d - 1, by omega⟩
        have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩,
        eventually_pos_of_tendsto_pos hdiv_lim hpos_lim] with γ ⟨h0, h1⟩ hF0 hq
      obtain ⟨hd1, hd2⟩ := hdel_eq h0 h1 (ne_of_gt hF0)
      have h1sub : 0 < 1 - γ ^ pathUnit d := by
        have : γ ^ pathUnit d < 1 := pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
        linarith
      have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
      have hnum : 0 < deltaScale hd pf π (.s i) γ - (1 - γ ^ pathUnit d) :=
        (div_pos_iff_of_pos_right h1sub).mp hq
      exact ⟨by rw [hd1]; exact mul_pos hpow hnum, hd2⟩
  -- Eq. A.32: limits of vScale u for S2/S3 states!
  have hA32_sr : ∀ i : Fin d,
      Tendsto (vScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sc i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) ∧
      Tendsto (vScale hd pf π (.sz i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
    intro i
    have hq_s0_lim : Tendsto (fun γ => qScale hd pf π (.s i) false γ) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b')) := by
      have h1 : Tendsto (fun γ => γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ)
          (𝓝[<] (1 : ℝ)) (𝓝 (1 * encCycleLim hd pf b')) :=
        (tendsto_pow_one_left _).mul (hnextS_lim i)
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      exact ((hA27 i h0 h1).2.1).symm
    have hq_s1_lim : Tendsto (fun γ => qScale hd pf π (.s i) true γ) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b')) := by
      refine (hs_lim i).congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      exact ((hA27 i h0 h1).2.2.1).symm
    have h1sub0 : Tendsto (fun γ : ℝ => 1 - γ ^ pathUnit d) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_one_left (pathUnit d))
    have hsr0 : Tendsto (vScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ + (1 - γ ^ pathUnit d)) +
          qScale hd pf π (.s i) false γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + encCycleLim hd pf b')) :=
        ((((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add h1sub0).add hq_s0_lim
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i + 0) + encCycleLim hd pf b' =
          encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      have er0 := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
      change vScale hd pf π (.sr0 i) γ = qScale hd pf π (.sr0 i) true γ at er0
      rw [qScale_eq] at er0
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true] at er0
      rw [er0, div_scaleDen_sr0_true hd pf i h0 (ne_of_gt hF0), (hA27 i h0 h1).2.1]
    have hsr1 : Tendsto (vScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
      have hcomb : Tendsto (fun γ =>
          (-8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ) +
          qScale hd pf π (.s i) true γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 ((-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + encCycleLim hd pf b')) :=
        (((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul (-8)).sub (tendsto_fRat hd pf i)).add hq_s1_lim
      have hv : (-8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) + encCycleLim hd pf b' =
          encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have er1 := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
      change vScale hd pf π (.sr1 i) γ = qScale hd pf π (.sr1 i) true γ at er1
      rw [qScale_eq] at er1
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at er1
      have hqs1 : qScale hd pf π (.s i) true γ = γ ^ pathUnit d * vScale hd pf π (.s1 i) γ := by
        rw [qScale_eq]
        have hz : blockDiscRew hd pf (.s i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
      rw [er1, div_scaleDen_sr1_true hd pf i h0, hqs1]
    have hsr2 : Tendsto (vScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
      refine hsr1.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have er1 := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
      have er2 := vScale_eq_qScale hd pf π (.sr2 i) h0 h1
      change vScale hd pf π (.sr1 i) γ = qScale hd pf π (.sr1 i) true γ at er1
      change vScale hd pf π (.sr2 i) γ = qScale hd pf π (.sr2 i) true γ at er2
      rw [qScale_eq] at er1 er2
      simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul] at er1 er2
      rw [er1, er2, div_scaleDen_sr1_true hd pf i h0, div_scaleDen_sr2_true hd pf i h0]
    have hsz : Tendsto (vScale hd pf π (.sz i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
      have hmul := (tendsto_pow_one_left (pathUnit d)).mul hsr0
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have ez := vScale_eq_qScale hd pf π (.sz i) h0 h1
      change vScale hd pf π (.sz i) γ = qScale hd pf π (.sz i) false γ at ez
      rw [qScale_eq] at ez
      have hz : blockDiscRew hd pf (.sz i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
      simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
        blockTarget, ite_true, one_mul] at ez
      exact ez.symm
    have hsc : Tendsto (vScale hd pf π (.sc i)) (𝓝[<] (1 : ℝ))
        (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
      cases hci : π (.sc i) with
      | false =>
        refine hsz.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have ec := vScale_eq_qScale hd pf π (.sc i) h0 h1
        have ez := vScale_eq_qScale hd pf π (.sz i) h0 h1
        rw [hci, qScale_eq] at ec
        change vScale hd pf π (.sz i) γ = qScale hd pf π (.sz i) false γ at ez
        rw [qScale_eq] at ez
        have hzc : blockDiscRew hd pf (.sc i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        have hzz : blockDiscRew hd pf (.sz i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hzc, hzz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul] at ec ez
        rw [ec, ez]
      | true =>
        have hmul := (tendsto_pow_one_left (pathUnit d)).mul hsr1
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have ec := vScale_eq_qScale hd pf π (.sc i) h0 h1
        rw [hci, qScale_eq] at ec
        have hzc : blockDiscRew hd pf (.sc i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hzc, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul] at ec
        exact ec.symm
    exact ⟨hsr0, hsr1, hsr2, hsc, hsz⟩
  have hsb0_lim : Tendsto (vScale hd pf π (.sb ⟨0, by omega⟩)) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    have hcomb : Tendsto (fun γ =>
        γ ^ (4 * pathUnit d) * (γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ -
          8 * fRat hd pf ⟨d - 1, by omega⟩ γ))
        (𝓝[<] (1 : ℝ)) (𝓝 (1 * (1 * encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩))) :=
      (tendsto_pow_one_left _).mul (((tendsto_pow_one_left _).mul (hs_lim ⟨0, by omega⟩)).sub
        ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 8))
    have hv : 1 * (1 * encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩) =
        encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ := by ring
    rw [hv] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    exact (hA28 ⟨0, by omega⟩ h0 h1).symm
  have hscm1_lim : Tendsto (vScale hd pf π .scm1) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    have hcomb : Tendsto (fun γ => 4 * fRat hd pf ⟨d - 1, by omega⟩ γ +
        γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ)
        (𝓝[<] (1 : ℝ))
        (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩))) :=
      ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4).add ((tendsto_pow_one_left _).mul hsb0_lim)
    have hv : 4 * fLim hd pf ⟨d - 1, by omega⟩ + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩) =
        encCycleLim hd pf b' - 4 * fLim hd pf ⟨d - 1, by omega⟩ := by ring
    rw [hv] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    have em := vScale_eq_qScale hd pf π .scm1 h0 h1
    rw [qScale_eq] at em
    simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_false, one_mul] at em
    rw [em, div_scaleDen_scm1 hd pf (π .scm1) h0]
  have hszm1_lim : Tendsto (vScale hd pf π .szm1) (𝓝[<] (1 : ℝ))
      (𝓝 (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) := by
    have hcomb := (tendsto_pow_one_left (pathUnit d)).mul hsb0_lim
    rw [one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
    have em := vScale_eq_qScale hd pf π .szm1 h0 h1
    rw [qScale_eq] at em
    have hzm : blockDiscRew hd pf .szm1 (π .szm1) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by cases π .szm1 <;> rfl)
    simp only [hzm, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
      blockTarget, ite_false, one_mul] at em
    exact em.symm
  exact ⟨hsc_sz_sign, hA32_sr, hsb0_lim, hscm1_lim, hszm1_lim⟩

private lemma step5_S3_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) (i : Fin d) :
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf (piStep4 b hb) (.sr0 i) γ < 0) ∧
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf (piStep4 b hb) (.sr1 i) γ < 0) ∧
    (∀ᶠ γ in 𝓝[<] (1 : ℝ), deltaScale hd pf (piStep4 b hb) (.sr2 i) γ < 0) := by
  let π := piStep4 b hb
  let b' := bitSucc b hb
  obtain ⟨_, hA32_sr, _, hscm1_lim, hszm1_lim⟩ := step5_sr_lemmas hd pf b hb
  refine ⟨?_, ?_, ?_⟩
  · have hsr0 := (hA32_sr i).1
    cases hi0 : i.1 with
    | zero =>
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ)) (𝓝 (-2 * fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr0 i) γ - (fRat hd pf i γ + γ ^ pathUnit d * vScale hd pf π .szm1 γ))
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              (fLim hd pf i + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)))) :=
          hsr0.sub ((tendsto_fRat hd pf i).add ((tendsto_pow_one_left _).mul hszm1_lim))
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            (fLim hd pf i + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) =
            -2 * fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
        change vScale hd pf π (.sr0 i) γ = qScale hd pf π (.sr0 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul,
          prevSz, hi0, lt_self_iff_false, dite_false]
        rw [div_scaleDen_sr0_false hd pf i h0]
      have hfi := fLim_ge_one hd pf i
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)
    | succ k =>
      have hsz_prev := (hA32_sr ⟨k, by omega⟩).2.2.2.2
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr0 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (fLim hd pf ⟨k, by omega⟩ - 2 * fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr0 i) γ - (fRat hd pf i γ + γ ^ pathUnit d * vScale hd pf π (.sz ⟨k, by omega⟩) γ))
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              (fLim hd pf i + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩)))) :=
          hsr0.sub ((tendsto_fRat hd pf i).add ((tendsto_pow_one_left _).mul hsz_prev))
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            (fLim hd pf i + 1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩)) =
            fLim hd pf ⟨k, by omega⟩ - 2 * fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr0 i) h0 h1
        change vScale hd pf π (.sr0 i) γ = qScale hd pf π (.sr0 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        simp only [blockLen, blockLenMult, effAction, hasTwoActions, blockTarget, ite_true, one_mul,
          prevSz, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
        rw [div_scaleDen_sr0_false hd pf i h0]
      have hstep := fLim_step hd pf k (by omega)
      have hfk := fLim_ge_one hd pf ⟨k, by omega⟩
      have hi_eq : (⟨k + 1, by omega⟩ : Fin d) = i := Fin.ext hi0.symm
      rw [hi_eq] at hstep
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)
  · have hsr1 := (hA32_sr i).2.1
    cases hi0 : i.1 with
    | zero =>
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (-4 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr1 i) γ - γ ^ pathUnit d * vScale hd pf π .scm1 γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              1 * (encCycleLim hd pf b' - 4 * fLim hd pf ⟨d - 1, by omega⟩))) :=
          hsr1.sub ((tendsto_pow_one_left _).mul hscm1_lim)
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            1 * (encCycleLim hd pf b' - 4 * fLim hd pf ⟨d - 1, by omega⟩) =
            -4 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
        change vScale hd pf π (.sr1 i) γ = qScale hd pf π (.sr1 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        have hz : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSc, hi0, lt_self_iff_false, dite_false]
      have hfd := fLim_ge_one hd pf ⟨d - 1, by omega⟩
      have hfi := fLim_ge_one hd pf i
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)
    | succ k =>
      have hsc_prev := (hA32_sr ⟨k, by omega⟩).2.2.2.1
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr1 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (fLim hd pf ⟨k, by omega⟩ - fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr1 i) γ - γ ^ pathUnit d * vScale hd pf π (.sc ⟨k, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩))) :=
          hsr1.sub ((tendsto_pow_one_left _).mul hsc_prev)
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩) =
            fLim hd pf ⟨k, by omega⟩ - fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr1 i) h0 h1
        change vScale hd pf π (.sr1 i) γ = qScale hd pf π (.sr1 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        have hz : blockDiscRew hd pf (.sr1 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSc, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
      have hstep := fLim_step hd pf k (by omega)
      have hfk := fLim_ge_one hd pf ⟨k, by omega⟩
      have hi_eq : (⟨k + 1, by omega⟩ : Fin d) = i := Fin.ext hi0.symm
      rw [hi_eq] at hstep
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)
  · have hsr2 := (hA32_sr i).2.2.1
    cases hi0 : i.1 with
    | zero =>
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ)) (𝓝 (-fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr2 i) γ - γ ^ pathUnit d * vScale hd pf π .szm1 γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩))) :=
          hsr2.sub ((tendsto_pow_one_left _).mul hszm1_lim)
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩) = -fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr2 i) h0 h1
        change vScale hd pf π (.sr2 i) γ = qScale hd pf π (.sr2 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        have hz : blockDiscRew hd pf (.sr2 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, hi0, lt_self_iff_false, dite_false]
      have hfi := fLim_ge_one hd pf i
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)
    | succ k =>
      have hsz_prev := (hA32_sr ⟨k, by omega⟩).2.2.2.2
      have hdiff_lim : Tendsto (deltaScale hd pf π (.sr2 i)) (𝓝[<] (1 : ℝ))
          (𝓝 (fLim hd pf ⟨k, by omega⟩ - fLim hd pf i)) := by
        have hcomb : Tendsto (fun γ =>
            vScale hd pf π (.sr2 i) γ - γ ^ pathUnit d * vScale hd pf π (.sz ⟨k, by omega⟩) γ)
            (𝓝[<] (1 : ℝ))
            (𝓝 ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
              1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩))) :=
          hsr2.sub ((tendsto_pow_one_left _).mul hsz_prev)
        have hv : (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) -
            1 * (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf ⟨k, by omega⟩) =
            fLim hd pf ⟨k, by omega⟩ - fLim hd pf i := by ring
        rw [hv] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
        have er := vScale_eq_qScale hd pf π (.sr2 i) h0 h1
        change vScale hd pf π (.sr2 i) γ = qScale hd pf π (.sr2 i) true γ at er
        unfold deltaScale; rw [← er, qScale_eq]
        have hz : blockDiscRew hd pf (.sr2 i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
        simp only [hz, zero_div, zero_add, blockLen, blockLenMult, effAction, hasTwoActions,
          blockTarget, ite_true, one_mul, prevSz, hi0, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]
      have hstep := fLim_step hd pf k (by omega)
      have hfk := fLim_ge_one hd pf ⟨k, by omega⟩
      have hi_eq : (⟨k + 1, by omega⟩ : Fin d) = i := Fin.ext hi0.symm
      rw [hi_eq] at hstep
      exact eventually_neg_of_tendsto_neg hdiff_lim (by linarith)

/-- Iteration 5 (Appendix A.5): piStep4 b hb -> piEnc (bitSucc b hb). -/
theorem step5_eventually_ok {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (hb : ¬ allOnes b) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) γ := by
  let π := piStep4 b hb
  let b' := bitSucc b hb
  let cExp (i : Fin d) : ℕ := step5CExp i
  let Dsb (i : Fin d) (γ : ℝ) : ℝ := step5Dsb hd pf b hb i γ
  obtain ⟨_, hs_lim, hnextS_lim, hA27, _, _, _⟩ := step5_setup hd pf b hb
  obtain ⟨hA29, hDsb_sign⟩ := step5_sb_lemmas hd pf b hb
  obtain ⟨hsc_sz_sign, hA32_sr, hsb0_lim, _, _⟩ := step5_sr_lemmas hd pf b hb
  unfold coreUpdateOK
  rw [Filter.eventually_all]
  intro u
  cases u with
  | s i =>
    cases hbi' : bitSucc b hb i with
    | false =>
      filter_upwards [eventually_in_Ioo] with γ ⟨h0, h1⟩
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.2 hbi'
      simpa [π, piStep4, piEnc, b', hbi'] using coreUpdateAt_of_zero hL
    | true =>
      filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i] with γ ⟨h0, h1⟩ hR
      have hL := (deltaScale_s_ladder hd pf π i h0 h1 rfl rfl).2.2.2.2.2.1 hbi' rfl rfl
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos (by rw [hL]; positivity)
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
    have hsc := (hA32_sr i).2.2.2.1
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s4 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-12 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ (2 * pathUnit d) * (vScale hd pf π (.sc i) γ - vScale hd pf π (nextS i) γ) +
          fRat hd pf i γ - 4 * fRat hd pf ⟨d - 1, by omega⟩ γ - 1 / 2 - rTerm hd pf i γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) - encCycleLim hd pf b') +
            fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0)) :=
        (((((tendsto_pow_one_left _).mul (hsc.sub (hnextS_lim i))).add (tendsto_fRat hd pf i)).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)).sub tendsto_const_nhds).sub
          (tendsto_rTerm_zero hd pf i)
      have hv : 1 * ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) - encCycleLim hd pf b') +
          fLim hd pf i - 4 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 - 0 =
          -12 * fLim hd pf ⟨d - 1, by omega⟩ - 1 / 2 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hF0
      exact (deltaScale_s4_when_s5_false hd pf π i h0 h1 (ne_of_gt hF0) rfl).symm
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | s5 i =>
    have hsz := (hA32_sr i).2.2.2.2
    have hdiff_lim : Tendsto (deltaScale hd pf π (.s5 i)) (𝓝[<] (1 : ℝ))
        (𝓝 (-8 * fLim hd pf ⟨d - 1, by omega⟩ - 2 * fLim hd pf i - 1 / 4)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.sz i) γ - vScale hd pf π (nextS i) γ) -
          fRat hd pf i γ - 1 / 4)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) - encCycleLim hd pf b') -
            fLim hd pf i - 1 / 4)) :=
        (((tendsto_pow_one_left _).mul (hsz.sub (hnextS_lim i))).sub (tendsto_fRat hd pf i)).sub tendsto_const_nhds
      have hv : 1 * ((encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩ - fLim hd pf i) - encCycleLim hd pf b') -
          fLim hd pf i - 1 / 4 = -8 * fLim hd pf ⟨d - 1, by omega⟩ - 2 * fLim hd pf i - 1 / 4 := by ring
      rw [hv] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_in_Ioo, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, _⟩ hF0
      exact (deltaScale_s5_eq hd pf π i h0 (ne_of_gt hF0)).symm
    have hge1 := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    have hfi := fLim_ge_one hd pf i
    filter_upwards [eventually_neg_of_tendsto_neg hdiff_lim (by linarith)] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sb i =>
    filter_upwards [eventually_in_Ioo, hDsb_sign i] with γ ⟨h0, h1⟩ hD
    have heq := (hA29 i h0 h1).2.2.2.1
    have hpow : 0 < γ ^ (4 * pathUnit d) := pow_pos h0 _
    cases hbi' : bitSucc b hb i with
    | true =>
      simp only [hbi', ite_true] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos (by rw [heq]; exact mul_pos hpow hD)
    | false =>
      simp only [hbi', Bool.false_eq_true, ite_false] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg (by rw [heq]; nlinarith)
  | sb1 i =>
    filter_upwards [eventually_in_Ioo, hDsb_sign i] with γ ⟨h0, h1⟩ hD
    have heq := (hA29 i h0 h1).2.2.1
    have hpow : 0 < γ ^ (3 * pathUnit d) := pow_pos h0 _
    cases hbi' : bitSucc b hb i with
    | true =>
      simp only [hbi', ite_true] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos (by rw [heq]; exact mul_pos hpow hD)
    | false =>
      simp only [hbi', Bool.false_eq_true, ite_false] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg (by rw [heq]; nlinarith)
  | sb2 i =>
    filter_upwards [eventually_in_Ioo, hDsb_sign i] with γ ⟨h0, h1⟩ hD
    have heq := (hA29 i h0 h1).2.1
    have hpow : 0 < γ ^ (2 * pathUnit d) := pow_pos h0 _
    cases hbi' : bitSucc b hb i with
    | true =>
      simp only [hbi', ite_true] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos (by rw [heq]; exact mul_pos hpow hD)
    | false =>
      simp only [hbi', Bool.false_eq_true, ite_false] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg (by rw [heq]; nlinarith)
  | sb3 i =>
    filter_upwards [eventually_in_Ioo, hDsb_sign i] with γ ⟨h0, h1⟩ hD
    have heq := (hA29 i h0 h1).1
    have hpow : 0 < γ ^ pathUnit d := pow_pos h0 _
    cases hbi' : bitSucc b hb i with
    | true =>
      simp only [hbi', ite_true] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos (by rw [heq]; exact mul_pos hpow hD)
    | false =>
      simp only [hbi', Bool.false_eq_true, ite_false] at hD
      simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg (by rw [heq]; nlinarith)
  | sb4 i =>
    filter_upwards [eventually_in_Ioo, eventually_pos_rTerm hd pf i,
      eventually_pos_evalPF hd pf ⟨d - 1, by omega⟩, eventually_pos_evalPF hd pf ⟨0, by omega⟩] with γ ⟨h0, h1⟩ hR hFd hF0
    have heq := (hA29 i h0 h1).2.2.2.2
    have hdel_s := (hA27 i h0 h1).1
    have hfpos : 0 < fRat hd pf ⟨d - 1, by omega⟩ γ := div_pos hFd hF0
    have hcpos : 0 < cExp i * pathUnit d := by have := pathUnit_ge_four hd; dsimp [cExp, step5CExp]; split_ifs <;> omega
    have h1sub : 0 < 1 - γ ^ (cExp i * pathUnit d) := by
      have : γ ^ (cExp i * pathUnit d) < 1 := pow_lt_one₀ h0.le h1 (by omega : cExp i * pathUnit d ≠ 0)
      linarith
    have h5lt : γ ^ (5 * pathUnit d) < 1 :=
      pow_lt_one₀ h0.le h1 (by have := pathUnit_ge_four hd; omega)
    have hle : γ ^ pathUnit d * deltaScale hd pf π (.s i) γ - rTerm hd pf i γ < 0 := by
      rw [hdel_s]
      cases hbi' : bitSucc b hb i with
      | false => simp; linarith
      | true =>
        simp only [ite_true]
        have hp5 : γ ^ pathUnit d * γ ^ (4 * pathUnit d) = γ ^ (5 * pathUnit d) := by
          rw [← pow_add]; congr 1; ring
        have : γ ^ pathUnit d * (γ ^ (4 * pathUnit d) * rTerm hd pf i γ) = γ ^ (5 * pathUnit d) * rTerm hd pf i γ := by
          rw [← mul_assoc, hp5]
        rw [this]
        have hlt_r : γ ^ (5 * pathUnit d) * rTerm hd pf i γ < 1 * rTerm hd pf i γ :=
          mul_lt_mul_of_pos_right h5lt hR
        linarith
    have hprod : 0 < 8 * fRat hd pf ⟨d - 1, by omega⟩ γ * (1 - γ ^ (cExp i * pathUnit d)) := by positivity
    have hneg : deltaScale hd pf π (.sb4 i) γ < 0 := by
      rw [heq]; dsimp only [Dsb, step5Dsb]; linarith
    exact coreUpdateAt_of_neg hneg
  | sd =>
    have hdiff_lim : Tendsto (deltaScale hd pf π .sd) (𝓝[<] (1 : ℝ))
        (𝓝 (4 * fLim hd pf ⟨d - 1, by omega⟩)) := by
      have hcomb : Tendsto (fun γ =>
          γ ^ pathUnit d * (vScale hd pf π (.s ⟨0, by omega⟩) γ - vScale hd pf π (.sb ⟨0, by omega⟩) γ) -
          4 * fRat hd pf ⟨d - 1, by omega⟩ γ)
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 * (encCycleLim hd pf b' - (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) -
            4 * fLim hd pf ⟨d - 1, by omega⟩)) :=
        ((tendsto_pow_one_left _).mul ((hs_lim ⟨0, by omega⟩).sub hsb0_lim)).sub
          ((tendsto_fRat hd pf ⟨d - 1, by omega⟩).const_mul 4)
      have hv : 1 * (encCycleLim hd pf b' - (encCycleLim hd pf b' - 8 * fLim hd pf ⟨d - 1, by omega⟩)) -
          4 * fLim hd pf ⟨d - 1, by omega⟩ = 4 * fLim hd pf ⟨d - 1, by omega⟩ := by ring
      rw [hv] at hcomb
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
    filter_upwards [hsc_sz_sign i] with γ ⟨h1, _⟩
    cases hbi' : bitSucc b hb i with
    | true => simp only [hbi', ite_true] at h1; simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos h1
    | false => simp only [hbi', Bool.false_eq_true, ite_false] at h1; simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg h1
  | sz i =>
    filter_upwards [hsc_sz_sign i] with γ ⟨h1, h2⟩
    rw [← h2] at h1
    cases hbi' : bitSucc b hb i with
    | true => simp only [hbi', ite_true] at h1; simpa [piEnc, b', hbi'] using coreUpdateAt_of_pos h1
    | false => simp only [hbi', Bool.false_eq_true, ite_false] at h1; simpa [piEnc, b', hbi'] using coreUpdateAt_of_neg h1
  | scm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .scm1 γ rfl)
  | szm1 =>
    filter_upwards with γ
    exact coreUpdateAt_of_zero (deltaScale_single_action hd pf π .szm1 γ rfl)
  | sr0 i =>
    filter_upwards [(step5_S3_ok hd pf b hb i).1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr1 i =>
    filter_upwards [(step5_S3_ok hd pf b hb i).2.1] with γ hγ
    exact coreUpdateAt_of_neg hγ
  | sr2 i =>
    filter_upwards [(step5_S3_ok hd pf b hb i).2.2] with γ hγ
    exact coreUpdateAt_of_neg hγ

/-- Combined theorem: there exists a single rational discount γ ∈ (0, 1) where all 5 steps
    of every binary increment (from 0 up to 2^d - 3) succeed simultaneously! -/
theorem exists_counter_gamma {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) :
    ∃ γ : ℚ, 0 < γ ∧ γ < 1 ∧ 0 < scaleDen hd pf (γ : ℝ) ∧
      ∀ (b : Fin d → Bool) (hb : ¬ allOnes b) (_hb' : ¬ allOnes (bitSucc b hb)),
        coreUpdateOK hd pf (piEnc b) (piStep1 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) (γ : ℝ) ∧
        coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) (γ : ℝ) := by
  have hall : ∀ᶠ γ in 𝓝[<] (1 : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < scaleDen hd pf γ ∧
      ∀ b : Fin d → Bool,
        ∀ (hb : ¬ allOnes b) (hb' : ¬ allOnes (bitSucc b hb)),
          coreUpdateOK hd pf (piEnc b) (piStep1 b hb) γ ∧
          coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) γ ∧
          coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) γ ∧
          coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) γ ∧
          coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) γ := by
    have hfor_all : ∀ᶠ γ in 𝓝[<] (1 : ℝ), ∀ b : Fin d → Bool,
        ∀ (hb : ¬ allOnes b) (hb' : ¬ allOnes (bitSucc b hb)),
          coreUpdateOK hd pf (piEnc b) (piStep1 b hb) γ ∧
          coreUpdateOK hd pf (piStep1 b hb) (piStep2 b hb) γ ∧
          coreUpdateOK hd pf (piStep2 b hb) (piStep3 b hb) γ ∧
          coreUpdateOK hd pf (piStep3 b hb) (piStep4 b hb) γ ∧
          coreUpdateOK hd pf (piStep4 b hb) (piEnc (bitSucc b hb)) γ := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb : allOnes b
      · filter_upwards with _ hb' _; exact absurd hb hb'
      · by_cases hb' : allOnes (bitSucc b hb)
        · filter_upwards with _ _ hb''; exact absurd hb' hb''
        · filter_upwards [step1_eventually_ok hd pf b hb, step2_eventually_ok hd pf b hb hb',
            step3_eventually_ok hd pf b hb, step4_eventually_ok hd pf b hb,
            step5_eventually_ok hd pf b hb] with γ h1 h2 h3 h4 h5 _ _
          exact ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_in_Ioo, eventually_pos_scaleDen hd pf, hfor_all] with γ ⟨h0, h1⟩ hden hok
    exact ⟨h0, h1, hden, hok⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨ε, hεpos, hε⟩ := hall
  have hlt : max (0 : ℝ) (1 - ε / 2) < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨γ, hγlo, hγhi⟩ := exists_rat_btwn hlt
  have hγ0 : (0 : ℝ) < (γ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hγlo
  have hγ1 : (γ : ℝ) < 1 := hγhi
  have hdist : dist (γ : ℝ) 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - ε / 2 < (γ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hγlo
    linarith
  obtain ⟨_, _, hden, hok⟩ := hε hdist hγ1
  exact ⟨γ, by exact_mod_cast hγ0, by exact_mod_cast hγ1, hden, hok⟩

end RefuteHowardQuarter
