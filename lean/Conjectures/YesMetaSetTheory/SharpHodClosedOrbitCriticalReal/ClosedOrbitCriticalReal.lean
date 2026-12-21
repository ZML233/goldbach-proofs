import Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal.ClosedOrbitRestriction
import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal

/-! # 由局部图迹得到 HOD 的临界序列实数

从原背景映射构造闭合秩段上的实际限制函数。同一背景映射产生实际临界序列图，
再由背景反射层中的图参数读回全部查询。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 局部图迹给出实际限制函数。背景序数列有界性给出同一临界序列的全部真值位。 -/
theorem sharp4HOD_closed_orbit_critical_real_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω κ : M.Domain} (hw : M.IsOmega ω) (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ)
    (trace : HodBoundedOrbitGraph_d Z κ (fun x => identify (f x))) :
    ∃ α V X F : M.Domain, V_d (kp_pair_l (ZF.modelsKP Z)) α V ∧ M.IsLimitOrdinal α ∧ M.mem κ X ∧
      (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F X X ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔ M.mem x X ∧ M.mem y X ∧ y = identify (f x)) ∧
      ∃ j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain,
        Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
        ∃ (s : Nat → ((hod_model_l Z)).Domain) (G δ W Y D : M.Domain),
          (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
          (∀ k, M.IsOrdinal (s k).val) ∧ (∀ k, s (k + 1) = j (s k)) ∧
          (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
          (∀ k, identify (f (s k).val) ≠ (s k).val) ∧
          (∀ k, M.mem (s k).val X) ∧
          (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
          V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
          (∃ ne : Nonempty {x : M.Domain // M.mem x W},
            Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) ∧
          M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
          (∀ k, M.mem (s k).val Y) ∧ HodCriticalInternalRead_d Z ω D s ∧
          ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
            ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨α, V, X, F, rank, limit, seed, cut, fn, exactGraph⟩ :=
    (sharp4HOD_closed_orbit_restriction_iff_l Z ZN wf f elem identify classImage membership
      ordinal moved).mp trace
  have restrict (x : ((hod_model_l Z)).Domain) (hx : M.mem x.val V) :
      M.mem (identify (f x.val)) X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (identify (f x.val)) F := by
    obtain ⟨y, hy, edge⟩ := fn.2.2 x.val ((cut x.val).mpr ⟨hx, x.property⟩)
    have eq := ((exactGraph x.val y).mp edge).2.2
    exact eq ▸ ⟨hy, edge⟩
  have seedV := ((cut κ).mp seed).1
  obtain ⟨j, elemJ, inj, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves, orbit,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, bits, growth⟩ :=
    Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal Z ZN wf bounded f elem identify classImage
      membership hw rank ordinal moved seedV fn.1 (fun x hx => (restrict x hx).2)
      (fun x hx => ((cut _).mp (restrict x hx).1).1)
  have start : M.mem (s 0).val X := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord 0) ordinal with eq | less | more
    · exact eq.symm ▸ seed
    · exact (cut _).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank κ seedV (s 0).val less, (s 0).property⟩
    · let a : ((hod_model_l Z)).Domain := ⟨κ, hod_ordinal_l Z ordinal⟩
      exact (moved ((image a).symm.trans
        (congrArg (fun x : ((hod_model_l Z)).Domain => x.val) (fixed a more)))).elim
  have insideX (n : Nat) : M.mem (s n).val X := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [next n, image (s n)]
      exact (restrict (s n) ((cut _).mp ih).1).1
  exact ⟨α, V, X, F, rank, limit, seed, cut, fn, exactGraph,
    j, elemJ, inj, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves, insideX, orbit,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, bits, growth⟩

end YesMetaZFC.SetTheory.InnerModel
