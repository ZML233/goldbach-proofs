import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.BackgroundRankReflection
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.GraphParameterCriticalReal

/-! # 由背景秩反射构造 HOD 的临界序列实数

先由原嵌入固定实际轨道图。背景秩反射选取同一个包含图的实际集合，
再用其图参数反射分离读取全部查询的实数。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在宿主序数列有界的背景中，从原嵌入和限制图得到统一实数、实际反射秩段及增长位。 -/
theorem sharp4HOD_background_canonical_real_of_embedding_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω α V F κ : M.Domain} (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V)
    (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ) (κV : M.mem κ V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (identify (f x.val)) F)
    (closed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (identify (f x.val)) V) :
    ∃ j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain,
      Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ (s : Nat → ((hod_model_l Z)).Domain) (G δ W Y D : M.Domain),
        (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
        V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
        (∃ ne : Nonempty {x : M.Domain // M.mem x W},
          Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) ∧
        M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
        (∀ k, M.mem (s k).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
        HodCriticalCanonicalReal_d Z ω D s ∧
        ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
          ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨j, elemJ, injJ, image, s, A, G, fixed, ord, next, increasing, moves, graph, orbit, read⟩ :=
    sharp4HOD_graph_parameter_canonical_real_of_embedding_l Z ZN wf f elem identify classImage membership
      hw rank ordinal moved κV fn same closed
  obtain ⟨δ, W, wRank, limit, gW, ne, reflect⟩ :=
    hod_background_rank_reflection_l Z wf bounded G
  have trans : M.TransitiveSet W := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) wRank
  have parameters : HodGraphParameterReflects_d ne G := HodGraphParameterReflects_d.of_elementary_l reflect
  obtain ⟨Y, D, transY, subY, graphY, insideY, bits, canonical, b, code, bit, growth⟩ :=
    read W trans gW ne parameters
  exact ⟨j, elemJ, injJ, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves,
    orbit, wRank, limit, gW, ⟨ne, reflect⟩, transY, subY, graphY, insideY, bits, canonical, b, code, bit, growth⟩

/-- 由原背景嵌入和限制图读回原生呈示及增长位。 -/
theorem sharp4HOD_background_critical_real_of_embedding_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω α V F κ : M.Domain} (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V)
    (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ) (κV : M.mem κ V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (identify (f x.val)) F)
    (closed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (identify (f x.val)) V) :
    ∃ j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain,
      Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ (s : Nat → ((hod_model_l Z)).Domain) (G δ W Y D : M.Domain),
        (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
        V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
        (∃ ne : Nonempty {x : M.Domain // M.mem x W},
          Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) ∧
        M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
        (∀ k, M.mem (s k).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
        ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
          ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨j, elemJ, injJ, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves,
    orbit, wRank, limit, gW, reflect, transY, subY, graphY, insideY, bits, _, growth⟩ :=
    sharp4HOD_background_canonical_real_of_embedding_l Z ZN wf bounded f elem identify classImage
      membership hw rank ordinal moved κV fn same closed
  exact ⟨j, elemJ, injJ, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves,
    orbit, wRank, limit, gW, reflect, transY, subY, graphY, insideY, bits, growth⟩

end YesMetaZFC.SetTheory.InnerModel
