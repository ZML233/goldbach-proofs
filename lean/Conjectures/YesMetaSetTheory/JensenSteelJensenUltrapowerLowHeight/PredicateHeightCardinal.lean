import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 任意谓词 Jensen 层的大小由序数截面控制

固定谓词后，有限序数名字的值唯一。取这些有限参数集的枚举作实际定义域，
得到从序数截面的有限列空间的一部分到原层的满射。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ja_seq_name_d / ja_seq_name_m (A X f x) in M using k, k.1, (kp_pair_l k) :=
  ⟪x ∈ X ∧ ∃ p, Formula.satisfies_isRange_iff(p, f) ∧
    ∃ T ∈ X, ∃ W ∈ X, Ra_si_name_d(A, T, W, p, x)⟫

variable (Z : M.Models ZF)

/-- 相对层的外部序数截面有无限基数界时，整个层有相同的界。 -/
theoremₛ ja_cardinal_bound_by_height_l {ω A α X δ χ : M.Domain}
    (hw : M.IsOmega ω) (oα : M.IsOrdinal α) (level : Ja_value_d A α X)
    (height : Ra_height_d δ X) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (ordinals : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ χ) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ := by
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain ⟨S, finite⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw δ
  obtain ⟨g, small⟩ := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf ordinals finite
  obtainₛ D, read := ⟪f ∈ S | ∃ x ∈ X, Ja_seq_name_d(A, X, f, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, fn, graph := ⟪f ∈ D ↦ x ∈ X | Ja_seq_name_d(A, X, f, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro f hf
    obtain ⟨_, x, _, name⟩ := (read f).mp hf
    exact ⟨x, name⟩
  case unique =>
    intro f _ x y hx hy
    obtain ⟨_, p, rangeP, T, _, W, _, nameX⟩ := hx
    obtain ⟨_, q, rangeQ, U, _, V, _, nameY⟩ := hy
    have same := Z.1.eq_of_same_members p q (fun t => (rangeP t).trans (rangeQ t).symm)
    subst q
    exact ra_si_name_unique_l Z hw nameX nameY
  case bound => exact fun _ _ _ value => value.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) h D X := by
    intro x hx
    obtain ⟨p, hp, fin, ord, T, hT, W, hW, name⟩ := ra_si_name_cover_l Z hw oα level hx
    obtain ⟨n, hn, bound⟩ := fin
    obtain ⟨m, f, hm, _, enum⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) hn bound
    have sub : M.MemberSubset p δ := fun a ha => (height a).mpr ⟨tr p hp a ha, ord a ha⟩
    have fS := (finite f).mpr ⟨m, hm, enum.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub⟩
    have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) p f := fun y => ⟨fun hy => by
      obtain ⟨i, _, edge⟩ := enum.2 y hy
      exact ⟨i, edge⟩, fun ⟨_, edge⟩ => enum.1.1.output_mem_of_pairMember edge⟩
    have value : Ja_seq_name_d k A X f x := ⟨hx, p, range, T, hT, W, hW, name⟩
    have fD := (read f).mpr ⟨fS, x, hx, value⟩
    exact ⟨f, fD, (graph f x).mpr ⟨fD, value⟩⟩
  obtainₛ j, inc := ⟪D ↪ S⟫ using (kp_pair_l (ZF.modelsKP Z)) via (fun f hf => ((read f).mp hf).1)
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z inf.1.1 (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc small) fn onto

end YesMetaZFC.SetTheory.InnerModel
