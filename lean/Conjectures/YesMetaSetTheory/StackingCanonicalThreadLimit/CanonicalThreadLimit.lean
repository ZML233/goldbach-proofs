import Conjectures.YesMetaSetTheory.StackingCanonicalThreadLimit.ThreadTransitiveLimit

/-! # 从规范方片的贯穿选出传递极限

从假定的贯穿实际分离规范偏方片的同侧闭无界指标。逐行初段等式
交给分量及过渡映射的构造，然后沿此指标集取良基带谓词直极限。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 贯穿的同侧限制及其阶段构造给出保持隶属与谓词的同一个传递极限。 -/
theorem stacking_canonical_thread_limit_l (Z : M.Models ZF)
    {ω κ ν S S₀ S₁ F D : M.Domain}
    (hw : M.IsOmega ω) (small : M.mem ω κ)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (index : Oc_club_d ν S) (thread : Oc_club_d ν D)
    (graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (traces : ∀ β, M.mem β ν → M.mem β S → Oc_acc_d D β →
      ∃ C, Rd_entry_d β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β)
    (sides : ∀ β C, M.mem β S → Rd_entry_d β C F →
      (M.mem β S₀ ∧ M.MemberSubset C S₀) ∨ (M.mem β S₁ ∧ M.MemberSubset C S₁))
    (disjoint : ∀ β, M.mem β S₀ → ¬ M.mem β S₁)
    (build : ∀ B L, Oc_club_d ν B → (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) →
      (∀ β, M.mem β B → ∃ C, Rd_entry_d β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β) →
      (∀ α β A C, M.mem α B → M.mem β B → M.mem α β → Rd_entry_d α A F → Rd_entry_d β C F →
        M.mem α C ∧ ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x α) →
      Di_order_d B L →
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j)) →
      ∃ A p T R, Di_system_d B L A p T R ∧ (∃ x, M.mem x A) ∧
        ∀ i, M.mem i B → ∃ X E Y G, (∀ x, M.mem x X ↔ M.mem x A ∧ Rd_entry_d x i p) ∧
          Wc_iso_d X E Y G ∧
          ∀ x y, M.mem x X → M.mem y X → (Rd_entry_d x y E ↔ Rd_entry_d x y R ∧ x ≠ y)) :
    ∃ B L A p T R Y U c P H,
      Oc_club_d ν B ∧ (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) ∧
      (∀ β, M.mem β B ↔ M.mem β ν ∧ Oc_acc_d S β ∧ Oc_acc_d D β) ∧
      Di_system_d B L A p T R ∧ M.TransitiveSet Y ∧
      Di_limit_d A p T R H Y P ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y U P ∧
      (∀ x y u v, Rd_entry_d x y T → Rd_entry_d x u H → Rd_entry_d y v H → u = v) ∧
      ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p → Rd_entry_d x u H → Rd_entry_d y v H →
        (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y) ∧ (M.mem u U ↔ Rd_entry_d x x R) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨B, club, selected, side, rows, cuts⟩ :=
    stacking_thread_index_club_l I Z hw small cf index thread graph traces sides disjoint
  obtain ⟨_, sequence⟩ := cf.hasCofinalSequence
  obtain ⟨L, indexOrder, read⟩ := stacking_thread_index_order_l Z sequence.isLimitOrdinal club
  obtain ⟨A, p, T, R, system, hn, stages⟩ := build B L club side rows cuts indexOrder read
  obtain ⟨_, _, _, _, Y, _, U, c, P, H, _, _, _, iso, _, pred, limit, _, commutes, reads⟩ :=
    stacking_thread_transitive_limit_l Z hw cf small club dc read system hn stages
  exact ⟨B, L, A, p, T, R, Y, U, c, P, H, club, side, selected, system, iso.transitive, limit, pred, commutes, reads⟩

end YesMetaZFC.SetTheory.Ideal
