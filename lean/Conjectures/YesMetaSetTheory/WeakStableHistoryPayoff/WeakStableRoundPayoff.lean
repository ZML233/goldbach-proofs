import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakTailRestriction

/-! # 弱迭代博弈的稳定轮次

一旦不下降轮次的迭代映射已经组成定向系统，删去任意更长的有限前段仍给出
同一个直极限及其良基性实数码。这里在对象模型中实际构造轮次尾段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从已有的不下降轮次起点再移到某轮 k，保留逐边读回的良基性收益码。 -/
theorem di_stable_round_real_payoff_l {ω B J z o D L A p T R q C S U n k : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (system : Di_system_d D L A p T R) (limit : Di_limit_d A p T R q C S)
    (rounds : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (orderRead : ∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ (i = j ∨ M.mem i j))
    (hk : M.mem k D) (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ H L₀ A₀ p₀ T₀ R₀ q₀ e w,
      (∀ i, M.mem i H ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
      Di_system_d H L₀ A₀ p₀ T₀ R₀ ∧ Di_limit_d A₀ p₀ T₀ R₀ q₀ C S ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω ∧ M.mem w B ∧
      (∀ i, (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
        (Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q₀ ∧ Rd_entry_d c i e)) ∧
      (∀ a b c d i j, Rd_entry_d c i e → Rd_entry_d d j e →
        (Rd_entry_d a c q → Rd_entry_d b d q →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p T R a b)) ∧
        (Rd_entry_d a c q₀ → Rd_entry_d b d q₀ →
          (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p₀ T₀ R₀ a b))) ∧
      (Wf_rel_d C S ↔ M.mem w U) := by
  obtainₛ H, members := ⟪i ∈ D | Rd_entry_d(k, i, L)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have ord := space.1.isOrdinal (ZF.modelsKP Z)
  have kω := ((rounds k).mp hk).1
  have spec (i : M.Domain) : M.mem i H ↔ M.mem i ω ∧ (k = i ∨ M.mem k i) := by
    constructor
    · intro hi
      obtain ⟨inD, ki⟩ := (members i).mp hi
      exact ⟨((rounds i).mp inD).1, ((orderRead k i).mp ki).2.2⟩
    · rintro ⟨iω, ki⟩
      have ni : n = i ∨ M.mem n i := by
        rcases ((rounds k).mp hk).2 with nk | nk
        · exact nk.symm ▸ ki
        · rcases ki with same | lt
          · exact Or.inr (same ▸ nk)
          · exact Or.inr ((ord.mem iω).transitive k lt n nk)
      have inD := (rounds i).mpr ⟨iω, ni⟩
      exact (members i).mpr ⟨inD, (orderRead k i).mpr ⟨hk, inD, ki⟩⟩
  have inside : M.MemberSubset H D := fun i hi => ((members i).mp hi).1
  have cofinal (i : M.Domain) (hi : M.mem i D) : ∃ j, M.mem j H ∧ Rd_entry_d i j L := by
    have iω := ((rounds i).mp hi).1
    rcases ord.compare_eq_l Z.1 kω iω with eq | lt | gt
    · exact ⟨i, (spec i).mpr ⟨iω, Or.inl eq⟩, system.order.refl i hi⟩
    · exact ⟨i, (spec i).mpr ⟨iω, Or.inr lt⟩, system.order.refl i hi⟩
    · exact ⟨k, (spec k).mpr ⟨kω, Or.inl rfl⟩, (orderRead i k).mpr ⟨hi, hk, Or.inr gt⟩⟩
  obtain ⟨L₀, A₀, p₀, T₀, R₀, q₀, e, w, restricted, tail, inject, real, field, edges, wins⟩ :=
    di_cofinal_real_payoff_l Z space pairing hz ho different system limit inside cofinal count payoff
  exact ⟨H, L₀, A₀, p₀, T₀, R₀, q₀, e, w, spec, restricted, tail, inject, real, field, edges, wins⟩

end YesMetaZFC.SetTheory.LargeCardinal
