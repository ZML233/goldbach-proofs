import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawCheckedStopCode

/-! # 首终止证据在实际历史截取下的读回 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 沿同一内部序数截取原请求、检查实数及应答。证据保留其轮次和原行号，
    截到终止轮之前则不再能用该实数证明有限正收益。 -/
theorem it_weak_checked_stop_code_cut_l {ω J z o κ η A W U k : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (ordinal : M.IsOrdinal k) :
    ∃ A₀ W₀ U₀, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) A₀ A k ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) W₀ W k ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) U₀ U k ∧
      ∀ b i e c f p, Np_d (kp_pair_l (ZF.modelsKP Z)) J i c p → It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J b e p f →
        (It_weak_checked_stop_code_d (ZF.modelsKP Z) ω J z o κ η A₀ W₀ U₀ b ↔
          M.mem i k ∧ It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i ∧
          It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f) := by
  obtainₛ A₀, cutA := ⟪A ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ W₀, cutW := ⟪W ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U₀, cutU := ⟪U ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readA (i v : M.Domain) (hi : M.mem i k) : Rd_entry_d i v A₀ ↔ Rd_entry_d i v A :=
    (cutA.2 i v).trans ⟨And.right, fun h => ⟨hi, h⟩⟩
  have readW (i w : M.Domain) (hi : M.mem i k) : Rd_entry_d i w W₀ ↔ Rd_entry_d i w W :=
    (cutW.2 i w).trans ⟨And.right, fun h => ⟨hi, h⟩⟩
  have readU (i a : M.Domain) (hi : M.mem i k) : Rd_entry_d i a U₀ ↔ Rd_entry_d i a U :=
    (cutU.2 i a).trans ⟨And.right, fun h => ⟨hi, h⟩⟩
  have continues (i : M.Domain) (hi : M.mem i k) :
      It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A₀ U₀ i ↔
        It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i := by
    have ordinary : It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A₀ U₀ i ↔
        It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i :=
      exists_congr fun v => exists_congr fun a => exists_congr fun b =>
        and_congr (readA i v hi) (and_congr (readU i a hi) Iff.rfl)
    exact and_congr ordinary (exists_congr fun v => and_congr (readA i v hi) Iff.rfl)
  have stop (i : M.Domain) (hi : M.mem i k) :
      It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A₀ U₀ i ↔
        It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i := by
    constructor
    · rintro ⟨iω, fail, prior⟩
      exact ⟨iω, fun go => fail ((continues i hi).mpr go),
        fun j ji => (continues j (ordinal.transitive i hi j ji)).mp (prior j ji)⟩
    · rintro ⟨iω, fail, prior⟩
      exact ⟨iω, fun go => fail ((continues i hi).mp go),
        fun j ji => (continues j (ordinal.transitive i hi j ji)).mpr (prior j ji)⟩
  have event (i e c f : M.Domain) (hi : M.mem i k) :
      It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A₀ W₀ U₀ i e c f ↔
        It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f :=
    exists_congr fun v => and_congr (readA i v hi) (or_congr Iff.rfl
      (exists_congr fun a => and_congr (readU i a hi) (or_congr Iff.rfl
        (and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun w => and_congr (readW i w hi) Iff.rfl))))
  refine ⟨A₀, W₀, U₀, cutA, cutW, cutU, fun b i e c f p coordinates tag => ⟨?_, ?_⟩⟩
  · rintro ⟨j, e', c', f', p', stopped, witnessed, coordinates', tag'⟩
    obtain ⟨roundEq, tagEq, rowEq, payloadEq⟩ :=
      it_weak_stop_code_coordinates_l Z pairing coordinates coordinates' tag tag'
    subst j e' c' f'
    have hi : M.mem i k := by
      obtain ⟨v, iv, _⟩ := witnessed
      exact ((cutA.2 i v).mp iv).1
    exact ⟨hi, (stop i hi).mp stopped, (event i e c f hi).mp witnessed⟩
  · rintro ⟨hi, stopped, witnessed⟩
    exact ⟨i, e, c, f, p, (stop i hi).mpr stopped, (event i e c f hi).mpr witnessed, coordinates, tag⟩

end YesMetaZFC.SetTheory.LargeCardinal
