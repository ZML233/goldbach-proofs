import Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer

/-! # 固定初段的 Jensen 后继

带谓词的有界初等图逐点固定一个层及其载体时，有限生成的微步继续被固定。
对对象模型中的自然数归纳得到整个宏后继的保持，并应用到第一核的逆坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一步内的原对象、rudimentary 值和谓词截口都由已固定的参数确定。 -/
private theoremₛ Spred_s0map_d.fixes_micro_l
    {X A c R Y B d S j U V : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Ra_closed_d A X)
    (tu : M.TransitiveSet U) (uu : Rd_entry_d U U j)
    (fixU : ∀ x, M.mem x U → Rd_entry_d x x j) (step : Ra_micro_d A U V) :
    Rd_entry_d V V j ∧ ∀ x, M.mem x V → Rd_entry_d x x j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have vx := ra_micro_closed_l k cl (f.inject.1.input_mem_of_pairMember uu) tu step
  obtain_dep ⟨T, P, succ, base, extend⟩ := step
  have tt := ra_succ_trans_l k.1 tu succ
  have fixT x (xt : M.mem x T) : Rd_entry_d x x j := by
    rcases (succ x).mp xt with xu | eq
    · exact fixU x xu
    · exact (k.1.eq_of_same_members x U eq).symm ▸ uu
  have trace x (xt : M.mem x T) : M.mem x A ↔ M.mem x B :=
    f.pred_l k sx sy (fixT x xt)
  have targetStep : Ra_micro_d B U V :=
    ⟨T, P, succ, base, (ra_extend_congr_l k
      (fun x xt y yx => trace y (tt x xt y yx))).mp extend⟩
  obtain_dep ⟨V', _, vv'⟩ := f.inject.1.2.2 V vx
  have imageStep := f.micro_l I k sx sy tx ty cl tu uu vv' ⟨T, P, succ, base, extend⟩
  have eqV := ra_micro_unique_l k imageStep targetStep
  refine ⟨eqV ▸ vv', ?_⟩
  intro x xv
  obtain_dep ⟨y, _, xy⟩ := f.inject.1.2.2 x (tx V vx x xv)
  rcases ((ra_step_iff_l k base).mp extend x).mp xv with old | rud | cut
  · exact fixT x old
  · obtain_dep ⟨op, a, b, t, at', bt, tt', value⟩ := rud
    have image := (f.rud_l I k sx sy tx ty op (fixT a at') (fixT b bt) (fixT t tt') xy).mp value
    exact rd_fun_unique_l k.1 image value ▸ xy
  · obtain_dep ⟨a, at', ha⟩ := cut
    have hb : Ra_cut_d B a x := ra_cut_iff_l.mpr (fun z =>
      ((ra_cut_iff_l.mp ha) z).trans (and_congr_right (fun za => trace z (tt a at' z za))))
    have image := (f.cut_l I k sx sy tx ty (fixT a at') xy).mp ha
    exact ra_cut_unique_l k.1 image hb ▸ xy

/-- 整个宏后继由对象模型内的有限生成图覆盖。
    原图逐点固定后继载体中的集合，两个谓词在该载体上的实际截口一致。 -/
theoremₛ Spred_s0map_d.fixed_successor_layer_l
    {ω X A c R Y B d S j U W : M.Domain}
    (hw : M.IsOmega ω)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Ra_closed_d A X)
    (tu : M.TransitiveSet U) (uu : Rd_entry_d U U j)
    (fixU : ∀ x, M.mem x U → Rd_entry_d x x j) (step : Ja_step_d A U W) :
    Ja_step_d B U W ∧ (∀ x, M.mem x W → Rd_entry_d x x j) ∧
      ∃ T, Ra_cut_d A W T ∧ Ra_cut_d B W T := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨P, F, fn, zero, succ, inside, _, cover⟩ := ja_step_finite_l Z hw tu step
  have fixStage i V (iv : Rd_entry_d i V F) :
      Rd_entry_d V V j ∧ ∀ x, M.mem x V → Rd_entry_d x x j := by
    apply hw.induction (fun b => ∀ D, Rd_entry_d b D F →
      Rd_entry_d D D j ∧ ∀ x, M.mem x D → Rd_entry_d x x j) ?_ ?_ ?_
      i (fn.input_mem_of_pairMember iv) V iv
    · obtainₛ T, ht := ⟪b ∈ ω | ∀ D, rd_entry0_sat_l(b, D, F) →
        rd_entry0_sat_l(D, D, j) ∧ (∀ x ∈ D, rd_entry0_sat_l(x, x, j))⟫
      exact ⟨T, ht⟩
    · intro e he D ed
      have eq := fn.1.2 e U D (zero e he) ed
      exact eq ▸ ⟨uu, fixU⟩
    · intro b bw ih a ab D ad
      obtain_dep ⟨E, _, be⟩ := fn.2.2 b bw
      obtain ⟨ee, fixE⟩ := ih E be
      exact f.fixes_micro_l Z sx sy tx ty cl (inside b E be).2 ee fixE (succ b a E D ab be ad)
  have fixW x (xw : M.mem x W) : Rd_entry_d x x j := by
    obtain_dep ⟨i, V, iv, xv⟩ := (cover x).mp xw
    exact (fixStage i V iv).2 x xv
  have trW := ja_step_trans_l K tu step
  have mark x (xw : M.mem x W) : M.mem x A ↔ M.mem x B := f.pred_l k sx sy (fixW x xw)
  have stepB := ja_step_congr_l K step (fun x xw y yx => mark y (trW x xw y yx))
  obtain_dep ⟨T, cut⟩ := ra_cut_exists_l k A W
  have cutB : Ra_cut_d B W T := ra_cut_iff_l.mpr (fun x =>
    ((ra_cut_iff_l.mp cut) x).trans (and_congr_right (mark x)))
  exact ⟨stepB, fixW, T, cut, cutB⟩

/-- 第一核的逆坍塌固定了第一归约载体的实际宏后继中的每个对象。
    这同时给出该后继的元素全部属于原壳，以及两个谓词的共同截口。 -/
theoremₛ Ra_c1_d.fixed_reduct_successor_l
    {ω A a c U ρ p H C D j b i V Q e R W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Ja_value_d A a U)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A a U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A a c U ρ p i V Q e R)
    (hi : M.mem i a) (hiρ : M.mem i ρ) (pos : ∃ t, M.mem t i)
    (step : Ja_step_d A V W) :
    Ja_step_d D V W ∧ M.MemberSubset W H ∧ (∀ x, M.mem x W → Rd_entry_d x x j) ∧
      ∃ T, Ra_cut_d A W T ∧ Ra_cut_d D W T := by
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨hV, vv, fixV, _⟩ := core.fixed_reduct_carrier_l Z hw oa hU reduct hi hiρ pos
  obtain_dep ⟨_, _, _, _, sx, sy, f⟩ := core.embedding
  obtain_dep ⟨W', stepD⟩ := ja_step_exists_l K D V
  obtain_dep ⟨stepA, fixW', T, cutD, cutA⟩ :=
    (f.s0_l I).fixed_successor_layer_l Z hw sx sy
      (ja_value_trans_l K core.level.2.1) (ja_value_trans_l K hU)
      (ja_value_closed_l K core.level.1 core.level.2.1) (ja_value_trans_l K hV) vv fixV stepD
  have ew := ja_step_unique_l K stepA step
  subst W'
  exact ⟨stepD, fun x hx => core.range.1.1.output_mem_of_pairMember (fixW' x hx),
    fixW', T, cutA, cutD⟩

end YesMetaZFC.SetTheory.InnerModel
