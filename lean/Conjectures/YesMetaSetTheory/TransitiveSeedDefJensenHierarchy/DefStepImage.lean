import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefSuccessor
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy

/-! # 纯隶属 Def 后继的满成员像 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}}

private theorem smem_empty_trace_iff_l {C : OrderedPairConvention} (I : C.Interpretation M)
    {c U T R : M.Domain} (empty : ∀ x, ¬ M.mem x T) :
    Smem_d I c U R ↔ Spred_d I c U T R := by
  have edge (x y : M.Domain) : (M.mem x y ∨ x = y ∧ M.mem x T) ↔ M.mem x y :=
    ⟨fun h => h.elim id (fun h => (empty x h.2).elim), Or.inl⟩
  constructor
  · intro h
    exact ⟨h.1, fun x hx => (empty x hx).elim, fun x y =>
      (h.2 x y).trans (and_congr_right fun _ => and_congr_right fun _ => (edge x y).symm)⟩
  · intro h
    exact ⟨h.1, fun x y =>
      (h.2.2 x y).trans (and_congr_right fun _ => and_congr_right fun _ => edge x y)⟩

private theorem jdef_subset_empty_trace_l {C : OrderedPairConvention} (I : C.Interpretation M)
    {ω U T Y : M.Domain} (empty : ∀ x, ¬ M.mem x T) :
    Jdef_subset_d I ω U Y ↔ Jpdef_subset_d I ω U T Y := by
  constructor
  · rintro ⟨sub, h | ⟨c, R, a, i, u, s, mem, code, hi, hu, cut⟩⟩
    · exact ⟨sub, Or.inl h⟩
    · exact ⟨sub, Or.inr ⟨c, R, a, i, u, s, (smem_empty_trace_iff_l I empty).mp mem,
        code, hi, hu, cut⟩⟩
  · rintro ⟨sub, h | ⟨c, R, a, i, u, s, pred, code, hi, hu, cut⟩⟩
    · exact ⟨sub, Or.inl h⟩
    · exact ⟨sub, Or.inr ⟨c, R, a, i, u, s, (smem_empty_trace_iff_l I empty).mpr pred,
        code, hi, hu, cut⟩⟩

/-- 同一个关系码读为纯隶属，或读为带空谓词迹的隶属。公式码和参数图逐项保留。 -/
private theorem jdef_step_empty_trace_l {C : OrderedPairConvention} (I : C.Interpretation M)
    {ω U T D : M.Domain} (empty : ∀ x, ¬ M.mem x T) :
    Jdef_step_d I ω U D ↔ Jpdef_step_d I ω U T D :=
  ⟨fun h Y => (h Y).trans (jdef_subset_empty_trace_l I empty),
    fun h Y => (h Y).trans (jdef_subset_empty_trace_l I empty).symm⟩

/-- 背景不必在宿主中良基。满成员嵌入保持 Def 的所有内部公式和内部有限参数。 -/
theorem jdef_step_full_image_zf_l {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω U D : M.Domain} (hw : M.IsOmega ω)
    (step : Jdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U D) :
    Jdef_step_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e U) (e D) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨T, hT⟩ := KP.exists_empty (ZF.modelsKP Z)
  have marked : M.MemberSubset T U := fun x h => (hT x h).elim
  have targetEmpty (y : N.Domain) (hy : N.mem y (e T)) : False := by
    obtain ⟨x, hx, _⟩ := (full T y).mp hy
    exact hT x hx
  have source : Jpdef_step_d I ω U T D := (jdef_step_empty_trace_l I hT).mp step
  exact (jdef_step_empty_trace_l J targetEmpty).mpr
    (jpdef_step_full_image_zf_l Z W e inj full hw marked source)

/-- 传递载体本身是其 Def 后继的一个元素。 -/
theorem jdef_carrier_mem_l (Z : M.Models ZF) {ω U D : M.Domain} (hw : M.IsOmega ω)
    (trans : M.TransitiveSet U) (step : Jdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U D) :
    M.mem U D := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨T, hT⟩ := KP.exists_empty (ZF.modelsKP Z)
  exact (jpdef_transitive_l Z hw trans (fun x hx => (hT x hx).elim)
    ((jdef_step_empty_trace_l I hT).mp step)).2.2.1

end YesMetaZFC.SetTheory.InnerModel.Relative
