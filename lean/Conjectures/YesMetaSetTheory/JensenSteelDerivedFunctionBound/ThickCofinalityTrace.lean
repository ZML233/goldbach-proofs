import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickClubCofinality

/-! # 栈内共尾度的背景共尾度

若栈内在 η 上计算出的共尾度为 μ，则栈内的实际递增共尾序列向上传递，
从而背景计算的 μ 与 η 的共尾度相同。这个等式用于 Jensen–Steel 4.19
由背景排除临界点的条件核验 4.15(b)。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X : M.Domain} (hx : M.TransitiveSet X)
  (nx : Nonempty {x // M.mem x X})
  (pair : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)

/-- 栈内共尾度的背景共尾度等于原序数的背景共尾度。 -/
theoremₛ stack_cofinality_has_ambient_cofinality_l {τ : M.Domain} {η μ : ((rt_model_l X nx)).Domain}
    (relativeCf : ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx Z.1 pair) μ η) (ambientCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η.val) :
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ.val := by
  obtain ⟨f, cofinal⟩ := relativeCf.hasCofinalSequence
  have lifted : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f.val μ.val η.val :=
    rt_cofinal_up_l hx nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) pair (ZF.modelsKP Z) f μ η cofinal
  obtain ⟨κ, hκ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (lifted.length_isLimitOrdinal Z)
  have nond : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f.val μ.val η.val :=
    ⟨lifted.1, ⟨lifted.isIncreasing.1, fun i hi j hj ij a b ia jb =>
      Or.inr (lifted.isIncreasing.2 i hi j hj ij a b ia jb)⟩,
      lifted.isLimit, lifted.2.2.2⟩
  have eq := nond.cofinality_eq_lengthCofinality Z (kp_pair_l (ZF.modelsKP Z)) hκ ambientCf
  exact eq ▸ hκ

/-- 若指定的临界点均避开背景共尾度 τ，则 club 的共尾度 τ 切片给出
    4.15(b) 所需的临界点排除条件。逐点使用栈内的共尾度见证。 -/
theoremₛ tau_trace_avoids_stack_criticals_l
    {δ κ τ D : M.Domain} (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ) (small : M.mem τ κ) (club : Oc_club_d δ D)
    (inside : M.MemberSubset δ X)
    (critical : M.Domain → Prop)
    (avoids : ∀ μ, critical μ → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (relativeExists : ∀ η (hη : M.mem η δ), M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η →
      ∃ μ : ((rt_model_l X nx)).Domain, ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx Z.1 pair) μ ⟨η, inside η hη⟩) :
    ∃ T, (∀ η, M.mem η T ↔ M.mem η D ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) ∧ Oc_unbounded_d δ T ∧
      (∀ η, M.mem η δ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η → Oc_acc_d T η → M.mem η T) ∧
      ∀ η, M.mem η T →
        ∃ hη : M.mem η X, ∃ μ : ((rt_model_l X nx)).Domain, ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx Z.1 pair) μ ⟨η, hη⟩ ∧ ¬ critical μ.val := by
  obtain ⟨T, spec, unbounded, closed⟩ := tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP Z)) Z cf regular small club
  refine ⟨T, spec, unbounded, closed, ?_⟩
  intro η hη
  obtain ⟨ηD, ambient⟩ := (spec η).mp hη
  have ηδ := club.1.1 η ηD
  obtain ⟨μ, relative⟩ := relativeExists η ηδ ambient
  exact ⟨inside η ηδ, μ, relative, fun forbidden =>
    avoids μ.val forbidden (stack_cofinality_has_ambient_cofinality_l Z hx nx pair relative ambient)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
