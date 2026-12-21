import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonOrbitTruth
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.ClosedOrbitCriticalReal

/-! # 同一 HOD 自嵌入的实际临界轨道和实数

从覆盖原轨道的局部图迹构造闭合秩段，再迭代其实际限制图。背景反射把轨道值送入解释程序的集合结构，
两边对同一个实数及原图的像完成全 HOD 读回。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)

/-- 从原局部图迹生成闭合秩段、临界轨道和两边的全 HOD 程序真值。 -/
theorem sharp4HOD_common_domain_code_l (wf : WellFounded M.mem)
    (bounded : HodCountableOrdBound_d M) (f : M.Domain → N.Domain) (elem : Pe_d f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a x, M.mem x (i a) ↔ ∃ b, N.mem b a ∧ i b = x)
    (equalHod : ∀ x : M.Domain, Hod_d x ↔ ∃ y : N.Domain, Hod_d y ∧ i y = x)
    {ω κ : M.Domain} (hw : M.IsOmega ω) (ordinal : M.IsOrdinal κ) (moved : i (f κ) ≠ κ)
    (trace : HodBoundedOrbitGraph_d Z κ (i ∘ f)) :
    ∃ (α V X F : M.Domain) (r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain) (k : ((hod_model_l ZN)).Domain → ((hod_model_l Z)).Domain)
        (s : Nat → ((hod_model_l Z)).Domain) (G D : M.Domain),
      HodClosedRankRestriction_d Z κ α V X F (i ∘ f) ∧
      HodCommonDomain_d Z ZN f i r k ∧ Pe_d (k ∘ r) ∧ Function.Injective (k ∘ r) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X ∧ (∀ n, M.mem (s n).val X) ∧
      HodCriticalOrbitCode_d Z ω (k ∘ r) s G D ∧
      (∀ x, M.mem x (s 0).val → i (f x) = x) ∧
      (∀ n, (s (n + 1)).val = i (f (s n).val)) ∧
      N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) (f G) (f ω) (f X) ∧
      (∀ n a, Num_d n a → Rd_entry_d a (r (s n)).val (f G)) ∧
      N.IsOmega (f ω) ∧ i (f D) = D ∧
      HodCriticalInternalRead_d ZN (f ω) (f D) (r ∘ s) ∧
      HodCriticalCanonicalReal_d ZN (f ω) (f D) (r ∘ s) := by
  obtain ⟨r, k, common⟩ := sharp4HOD_common_domain_l Z ZN f elem i inj full equalHod
  have image (x : ((hod_model_l Z)).Domain) : ((k ∘ r) x).val = i (f x.val) :=
    HodCommonDomain_d.value_l Z ZN common x
  have jElem : Pe_d (k ∘ r) := by
    intro n φ closed ρ
    obtain ⟨left, right⟩ := HodCommonDomain_d.formula_l Z ZN common φ closed ρ
    exact left.trans right
  have membership (x y : N.Domain) : Hod_d x → Hod_d y →
      (N.mem x y ↔ M.mem (i x) (i y)) := fun _ _ =>
    (KP.kp_mem_image_l i inj full (x := x) (a := y)).symm
  obtain ⟨α, V, X, F, rank, limit, seed, cut, fn, exactGraph⟩ :=
    (sharp4HOD_closed_orbit_restriction_iff_l Z ZN wf f elem i equalHod membership ordinal moved).mp trace
  have restriction : HodClosedRankRestriction_d Z κ α V X F (i ∘ f) :=
    ⟨rank, limit, seed, cut, fn, exactGraph⟩
  let a : ((hod_model_l Z)).Domain := ⟨κ, hod_ordinal_l Z ordinal⟩
  have movedA : (k ∘ r) a ≠ a := by
    intro eq
    exact moved ((image a).symm.trans (congrArg (fun x : ((hod_model_l Z)).Domain => x.val) eq))
  obtain ⟨s, fixed, ord, next, increasing, shift⟩ :=
    sharp4HOD_critical_sequence_l Z wf jElem ⟨a, ordinal, movedA⟩
  have start : M.mem (s 0).val X := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord 0) ordinal with eq | less | more
    · exact eq.symm ▸ restriction.seed
    · exact (cut (s 0).val).mpr
        ⟨v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank κ ((cut κ).mp seed).1 (s 0).val less, (s 0).property⟩
    · exact (movedA (fixed a more)).elim
  have row (x : ((hod_model_l Z)).Domain) (inX : M.mem x.val X) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val ((k ∘ r) x).val F := by
    obtain ⟨y, _, edge⟩ := restriction.fn.2.2 x.val inX
    have eq := ((restriction.exactGraph x.val y).mp edge).2.2
    exact (eq.trans (image x).symm) ▸ edge
  obtain ⟨G, graph, orbit⟩ := hod_critical_orbit_graph_l Z hw s next start restriction.fn row
  have inside (n : Nat) : M.mem (s n).val X := by
    obtain ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) n
    exact graph.output_mem_of_pairMember (orbit n b nb)
  obtain ⟨_, W, refRank, _, gW, _, ref⟩ := hod_background_rank_reflection_l Z wf bounded G
  have shiftQuery (q : HodCriticalQuery) (k : Nat) : q.truth s k ↔ q.truth s (k + 1) :=
    shift q.formula q.closed (fun j => q.indices.get j + k)
  obtain ⟨D, read, canonical, targetGraph, targetOrbit, hwN, realEq, targetRead, targetCanonical⟩ :=
    sharp4HOD_common_orbit_truth_l Z ZN wf f elem i inj full r common.restrictElementary common.restrictValue
      hw s shiftQuery graph orbit (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) refRank) gW (HodGraphParameterReflects_d.of_elementary_l ref)
  have code : HodCriticalOrbitCode_d Z ω (k ∘ r) s G D :=
    ⟨fixed, ord, next, increasing, ⟨X, graph⟩, orbit, read, canonical⟩
  have originalFixed (x : M.Domain) (hx : M.mem x (s 0).val) : i (f x) = x := by
    let x' : ((hod_model_l Z)).Domain := ⟨x, hod_transitive_l (s 0).property hx⟩
    exact (image x').symm.trans (congrArg (fun y : ((hod_model_l Z)).Domain => y.val) (fixed x' hx))
  have originalNext (n : Nat) : (s (n + 1)).val = i (f (s n).val) :=
    (congrArg (fun x : ((hod_model_l Z)).Domain => x.val) (next n)).trans (image (s n))
  exact ⟨α, V, X, F, r, k, s, G, D, restriction, common, jElem,
    Pe_d.injective_l (hod_model_ext_l Z) (hod_model_ext_l Z) jElem, graph, inside, code,
    originalFixed, originalNext, targetGraph, targetOrbit, hwN, realEq, targetRead, targetCanonical⟩

end YesMetaZFC.SetTheory.InnerModel
