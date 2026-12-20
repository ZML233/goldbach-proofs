import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure

/-! # 阶段和箭头载荷的原根实码

在阶段表的一个自然数行或箭头的一号子行上，先检验二值性、根和外延性。
无下降实码时坍塌外层图，由零号根读取结构码或箭头图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_payload_syntax_d / it_weak_raw_payload_syntax_m (ω J z v k) in M
    using I, (Extensional M) :=
  ⟪∃ b A R, Row_d(J,k,v,b) ∧ bc_binary_sat_l(ω,b) ∧
    It_weak_raw_relation_d(ω,J,v,k,A,R) ∧ z ∈ A ∧ wc_ext_sat_l(A,R)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_payload_checked_d / it_weak_raw_payload_checked_m (ω J z v k) in M
    using I, (Extensional M) :=
  ⟪It_weak_raw_payload_syntax_d(ω,J,z,v,k) ∧
    ¬ ∃ f, Fn0_d(ω,ω,f) ∧ It_weak_raw_challenge_d(ω,J,k,v,k,f)⟫

variable (Z : M.Models ZF)

/-- 在同一数字行上，把无下降实码判据变成实际根读值，反向排除原编号下降。 -/
theorem it_weak_raw_payload_checked_iff_l {ω J z v k : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) :
    It_weak_raw_payload_checked_d (kp_pair_l (ZF.modelsKP Z)) ω J z v k ↔
      ∃ b x, Row_d (kp_pair_l (ZF.modelsKP Z)) J k v b ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω b x := by
  constructor
  · rintro ⟨⟨b, A, R, row, binary, raw, zA, ext⟩, none⟩
    obtain ⟨D, L, read⟩ := wo_decode_l Z hω b
    obtain ⟨sameD, sameL⟩ := raw.unique_l Z (it_weak_raw_row_relation_l Z pairing row read)
    subst D L
    have wf : Wf_rel_d A R := by
      apply Classical.byContradiction
      intro ill
      obtain ⟨f, run, _⟩ := (wf_least_numeric_descent_exists_unique_l Z hω empty
        (raw.numbered_l (Z := Z))).mp ill
      obtain ⟨fA, desc⟩ := run.descent_l
      have real := fA.mono_target_l (raw.numbered_l (Z := Z))
      exact none ⟨f, real, (it_weak_raw_challenge_iff_l Z raw real).mpr ⟨Or.inl rfl, fA, desc⟩⟩
    obtain ⟨U, F, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf ext
    obtain ⟨x, _, root⟩ := iso.function.2.1 z zA
    exact ⟨b, x, row, binary, z, A, R, U, F, num_mem_l Z.1 (k := 0) hω empty, empty, read, iso, root⟩
  · rintro ⟨b, x, row, binary, o, A, R, U, F, _, empty', read, iso, root⟩
    have same := Z.1.eq_of_same_members o z (fun a => iff_of_false (empty' a) (empty a))
    subst o
    have raw := it_weak_raw_row_relation_l Z pairing row read
    refine ⟨⟨b, A, R, row, binary, raw, (iso.function.bound_l root).1, iso.extensional_l Z.1⟩, ?_⟩
    rintro ⟨f, real, step⟩
    obtain ⟨_, ff, desc⟩ := (it_weak_raw_challenge_iff_l Z raw real).mp step
    exact wf_no_desc_l Z hω (iso.well_founded_l (ZF.modelsKP Z)) ff desc

/-- 直接从阶段表的原坐标取得实际阶段行。 -/
theorem it_weak_raw_stage_of_payload_l {ω J z l α q a i : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (atStage : Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a i) (checked : It_weak_raw_payload_checked_d (kp_pair_l (ZF.modelsKP Z)) ω J z q a) :
    ∃ c, It_weak_raw_stage_d (kp_pair_l (ZF.modelsKP Z)) ω J l α q i c := by
  obtain ⟨b, c, row, root⟩ := (it_weak_raw_payload_checked_iff_l Z hω empty pairing).mp checked
  exact ⟨c, a, b, atStage, row, root⟩

end YesMetaZFC.SetTheory.LargeCardinal
