import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.GraphParameterReflection
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.RankCriticalReal
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CanonicalCriticalReal

/-! # 临界序列图的参数反射实数

同一内部实数读取全部公式及其同步移位。原函数图还读回一个明确的增长位，
证明原背景嵌入沿限制所给出的 HOD 映射移动临界点。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 读取相邻两项的严格成员关系。 -/
def hod_critical_step_query_l : HodCriticalQuery :=
  { indices := 0 :: 1 :: []
    formula := .mem .newest (.bound 1)
    closed := ⟨rfl, rfl⟩ }

theorem hod_critical_step_truth_l (s : Nat → ((hod_model_l Z)).Domain) (k : Nat) :
    hod_critical_step_query_l.truth s k ↔ M.mem (s k).val (s (k + 1)).val := by
  let ρ : Env ((hod_model_l Z)) 2 :=
    ⟨fun i => s (hod_critical_step_query_l.indices.get i + k), fun _ => s 0⟩
  change Formula.satisfies ρ (.mem .newest (.bound 1)) ↔ _
  refine (Formula.satisfies_mem_iff ρ .newest (.bound (1 : Fin 2))).trans ?_
  change M.mem (s (0 + k)).val (s (1 + k)).val ↔ M.mem (s k).val (s (k + 1)).val
  rw [Nat.zero_add, Nat.add_comm 1 k]

/-- 一个背景实数在每种原生呈示上读取宿主码及全部同步移位。 -/
def HodCriticalInternalRead_d (ω D : M.Domain) (s : Nat → ((hod_model_l Z)).Domain) : Prop :=
  M.MemberSubset D ω ∧
    (∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d Z ω q b) ∧
    ∀ q b, HodCriticalNativeCode_d Z ω q b →
      (M.mem b D ↔ ∃ p : HodCriticalQuery,
        HodCriticalQuery.decode q.encode = some p ∧ p.truth s 0) ∧
      ∀ k, M.mem b D ↔ q.truth s k

/-- 固定实际轨道图，沿其参数反射构造一个统一实数并读取相邻临界点的增长位。 -/
theorem sharp4HOD_graph_parameter_canonical_critical_real_l {ω A G W : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (s : Nat → ((hod_model_l Z)).Domain)
    (next : ∀ n, s (n + 1) = j (s n))
    (increasing : ∀ n, M.mem (s n).val (s (n + 1)).val)
    (shift : ∀ (q : HodCriticalQuery) k, q.truth s k ↔ q.truth s (k + 1))
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω A)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (trans : M.TransitiveSet W) (gW : M.mem G W)
    {ne : Nonempty {x : M.Domain // M.mem x W}} (reflect : HodGraphParameterReflects_d ne G) :
    ∃ Y D, M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
      (∀ n, M.mem (s n).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
      HodCriticalCanonicalReal_d Z ω D s ∧
      ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
        ∀ k, M.mem b D ↔ M.mem (s k).val (j (s k)).val := by
  obtain ⟨Y, transY, subY, newGraph, inside, reflectQuery⟩ :=
    hod_graph_parameter_reflection_l Z hw wf s graph orbit trans gW reflect
  let L := rt_model_l Y ⟨⟨(s 0).val, inside 0⟩⟩
  let t (n : Nat) : L.Domain := ⟨(s n).val, inside n⟩
  obtain ⟨D, small, baseRead, canonical⟩ :=
    sharp4HOD_reflected_canonical_real_l Z hw wf transY t s newGraph orbit reflectQuery
  have bits (q : HodCriticalQuery) (b : M.Domain) (code : HodCriticalNativeCode_d Z ω q b)
      (k : Nat) : M.mem b D ↔ q.truth s k := by
    induction k with
    | zero => exact baseRead q b code
    | succ k ih => exact ih.trans (shift q k)
  have codes := HodCriticalNativeCode_d.exists_l Z hw
  have read : HodCriticalInternalRead_d Z ω D s := by
    refine ⟨small, codes, fun q b code => ⟨?_, bits q b code⟩⟩
    refine (bits q b code 0).trans ⟨fun h => ⟨q, q.decode_encode_l, h⟩, ?_⟩
    rintro ⟨p, hp, truth⟩
    rw [q.decode_encode_l] at hp
    exact (Option.some.inj hp).symm ▸ truth
  obtain ⟨b, _, code⟩ := codes hod_critical_step_query_l
  have mem : M.mem b D := (bits hod_critical_step_query_l b code 0).mpr
    ((hod_critical_step_truth_l Z s 0).mpr (increasing 0))
  refine ⟨Y, D, transY, subY, newGraph, inside, read, canonical, b, code, mem, fun k => ?_⟩
  rw [← next k]
  exact (bits hod_critical_step_query_l b code k).trans (hod_critical_step_truth_l Z s k)

/-- 沿实际轨道图读取全部原生呈示及相邻项增长位。 -/
theorem sharp4HOD_graph_parameter_critical_real_l {ω A G W : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (s : Nat → ((hod_model_l Z)).Domain)
    (next : ∀ n, s (n + 1) = j (s n))
    (increasing : ∀ n, M.mem (s n).val (s (n + 1)).val)
    (shift : ∀ (q : HodCriticalQuery) k, q.truth s k ↔ q.truth s (k + 1))
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω A)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (trans : M.TransitiveSet W) (gW : M.mem G W)
    {ne : Nonempty {x : M.Domain // M.mem x W}} (reflect : HodGraphParameterReflects_d ne G) :
    ∃ Y D, M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
      (∀ n, M.mem (s n).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
      ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
        ∀ k, M.mem b D ↔ M.mem (s k).val (j (s k)).val := by
  obtain ⟨Y, D, transY, subY, graphY, inside, read, _, growth⟩ :=
    sharp4HOD_graph_parameter_canonical_critical_real_l Z hw wf s next increasing shift
      graph orbit trans gW reflect
  exact ⟨Y, D, transY, subY, graphY, inside, read, growth⟩

/-- 从原背景嵌入及真实限制图固定临界序列。后续反射条件只依赖已经构造的 G。
    读回的增长位使用原背景映射在每项上的像。 -/
theorem sharp4HOD_graph_parameter_canonical_real_of_embedding_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem)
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
      ∃ (s : Nat → ((hod_model_l Z)).Domain) (A G : M.Domain),
        (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω A ∧ (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
        ∀ (W : M.Domain), M.TransitiveSet W → M.mem G W →
          ∀ ne : Nonempty {x : M.Domain // M.mem x W}, HodGraphParameterReflects_d ne G →
            ∃ Y D, M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
              (∀ k, M.mem (s k).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
              HodCriticalCanonicalReal_d Z ω D s ∧
              ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
                ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨j, elemJ, inj, image, m, mκ, _, move⟩ :=
    sharp4HOD_self_embedding_l Z ZN f elem identify classImage membership ordinal moved
  have sameJ (x : ((hod_model_l Z)).Domain) (hx : M.mem x.val V) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val F := by
    rw [image x]
    exact same x hx
  have closedJ (x : ((hod_model_l Z)).Domain) (hx : M.mem x.val V) : M.mem (j x).val V := by
    rw [image x]
    exact closed x hx
  obtain ⟨s, A, G, fixed, ord, next, increasing, shift, _, _, _, graph, orbit⟩ :=
    sharp4HOD_rank_critical_graph_l Z hw rank wf elemJ (mκ.symm ▸ ordinal) move
      (mκ.symm ▸ κV) fn sameJ closedJ
  have moveValue (k : Nat) : (s (k + 1)).val = identify (f (s k).val) :=
    (congrArg (fun x : ((hod_model_l Z)).Domain => x.val) (next k)).trans (image (s k))
  have adjacent (k : Nat) : M.mem (s k).val (s (k + 1)).val := increasing k (k + 1) (Nat.lt_succ_self k)
  have moveAll (k : Nat) : identify (f (s k).val) ≠ (s k).val := by
    rw [← moveValue k]
    intro eq
    have edge := adjacent k
    rw [eq] at edge
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ edge
  refine ⟨j, elemJ, inj, image, s, A, G, fixed, ord, next, increasing, moveAll, graph, orbit, ?_⟩
  intro W trans gW ne reflect
  obtain ⟨Y, D, transY, sub, graphY, inside, read, canonical, b, code, named, step⟩ :=
    sharp4HOD_graph_parameter_canonical_critical_real_l Z hw wf s next adjacent shift graph orbit trans gW reflect
  exact ⟨Y, D, transY, sub, graphY, inside, read, canonical, b, code, named, fun k => by
    rw [← image (s k)]
    exact step k⟩

/-- 由原背景映射产生实际轨道图，供图参数反射读回原生呈示。 -/
theorem sharp4HOD_graph_parameter_real_of_embedding_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem)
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
      ∃ (s : Nat → ((hod_model_l Z)).Domain) (A G : M.Domain),
        (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
        (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
        (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω A ∧ (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
        ∀ (W : M.Domain), M.TransitiveSet W → M.mem G W →
          ∀ ne : Nonempty {x : M.Domain // M.mem x W}, HodGraphParameterReflects_d ne G →
            ∃ Y D, M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
              (∀ k, M.mem (s k).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
              ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
                ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨j, elemJ, inj, image, s, A, G, fixed, ord, next, increasing, moves, graph, orbit, read⟩ :=
    sharp4HOD_graph_parameter_canonical_real_of_embedding_l Z ZN wf f elem identify classImage
      membership hw rank ordinal moved κV fn same closed
  refine ⟨j, elemJ, inj, image, s, A, G, fixed, ord, next, increasing, moves, graph, orbit, ?_⟩
  intro W trans gW ne reflect
  obtain ⟨Y, D, transY, subY, graphY, inside, bits, _, growth⟩ := read W trans gW ne reflect
  exact ⟨Y, D, transY, subY, graphY, inside, bits, growth⟩

end YesMetaZFC.SetTheory.InnerModel
