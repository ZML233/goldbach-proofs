import Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal.ClosedOrbitRestriction
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.BackgroundCriticalReal

/-! # 独立闭合秩截段的临界序列与实数

最小被移序数由同一个 HOD 映射决定。实际轨道图的定义域是整个对象自然数集。
全 HOD 的规范程序真值进一步决定整个背景实数。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际限制图在闭合秩截段上读取同一个背景映射。 -/
structure HodClosedRankRestriction_d (κ α V X F : M.Domain) (g : M.Domain → M.Domain) : Prop where
  rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V
  limit : M.IsLimitOrdinal α
  seed : M.mem κ X
  cut : ∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x
  fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F X X
  exactGraph : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔ M.mem x X ∧ M.mem y X ∧ y = g x

/-- 临界序列、整个对象函数图及全 HOD 实数的读回数据。 -/
structure HodCriticalOrbitCode_d (ω : M.Domain) (j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain)
    (s : Nat → ((hod_model_l Z)).Domain) (G D : M.Domain) : Prop where
  fixed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val (s 0).val → j x = x
  ordinal : ∀ n, M.IsOrdinal (s n).val
  next : ∀ n, s (n + 1) = j (s n)
  increasing : ∀ n k, n < k → M.mem (s n).val (s k).val
  graph : ∃ X, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X
  orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G
  read : HodCriticalInternalRead_d Z ω D s
  canonical : HodCriticalCanonicalReal_d Z ω D s

/-- 外部良基性使对象 ω 的每一个图输入都有宿主数码，故相同轨道给出相同函数图。 -/
theorem hod_critical_orbit_graph_eq_l {ω X Y G J : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (s : Nat → ((hod_model_l Z)).Domain)
    (graphG : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (graphJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) J ω Y)
    (orbitG : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (orbitJ : ∀ n a, Num_d n a → Rd_entry_d a (s n).val J) : G = J := by
  have rows {A F : M.Domain} (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F ω A)
      (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val F) (a x : M.Domain) :
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x F ↔ ∃ n, Num_d n a ∧ x = (s n).val := by
    constructor
    · intro edge
      obtain ⟨n, na⟩ := std_of_acc_l (ZF.modelsKP Z) hw (wf.apply a) (graph.input_mem_of_pairMember edge)
      exact ⟨n, na, graph.1.2 a x (s n).val edge (orbit n a na)⟩
    · rintro ⟨n, na, rfl⟩
      exact orbit n a na
  exact graphG.1.1.eq_of_pairMember_iff Z.1 graphJ.1.1
    (fun a x => (rows graphG orbitG a x).trans (rows graphJ orbitJ a x).symm)

/-- 同一自嵌入的两份构造给出相同的临界序列、实际图及实际背景实数。 -/
theorem HodCriticalOrbitCode_d.eq_l {ω G J D E : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    {j j' : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} {s t : Nat → ((hod_model_l Z)).Domain}
    (source : HodCriticalOrbitCode_d Z ω j s G D)
    (target : HodCriticalOrbitCode_d Z ω j' t J E)
    (same : ∀ x, (j x).val = (j' x).val) :
    j = j' ∧ s = t ∧ G = J ∧ D = E := by
  have eqJ : j = j' := funext fun x => Subtype.ext (same x)
  subst j'
  have moved {r : Nat → ((hod_model_l Z)).Domain} (next : ∀ n, r (n + 1) = j (r n))
      (grow : ∀ n k, n < k → M.mem (r n).val (r k).val) : j (r 0) ≠ r 0 := by
    intro eq
    have edge := grow 0 1 Nat.zero_lt_one
    have collapse : r 1 = r 0 := (next 0).trans eq
    rw [collapse] at edge
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ edge
  have seed : s 0 = t 0 := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (source.ordinal 0) (target.ordinal 0) with eq | lt | gt
    · exact Subtype.ext eq
    · exact (moved source.next source.increasing (target.fixed (s 0) lt)).elim
    · exact (moved target.next target.increasing (source.fixed (t 0) gt)).elim
  have seq : s = t := by
    funext n
    induction n with
    | zero => exact seed
    | succ n ih =>
      exact (source.next n).trans ((congrArg j ih).trans (target.next n).symm)
  subst t
  obtain ⟨X, graphG⟩ := source.graph
  obtain ⟨Y, graphJ⟩ := target.graph
  exact ⟨rfl, rfl, hod_critical_orbit_graph_eq_l Z hw wf s graphG graphJ source.orbit target.orbit,
    HodCriticalCanonicalReal_d.eq_l Z source.canonical target.canonical⟩

/-- 单独使用一个闭合秩截段产生实际轨道图及其全 HOD 实数。 -/
theorem sharp4HOD_closed_rank_canonical_real_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω κ α V X F : M.Domain} (hw : M.IsOmega ω) (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ)
    (restriction : HodClosedRankRestriction_d Z κ α V X F (fun x => identify (f x))) :
    ∃ j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain,
      Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ (s : Nat → ((hod_model_l Z)).Domain) (G δ W Y D : M.Domain),
        HodCriticalOrbitCode_d Z ω j s G D ∧
        (∀ k, identify (f (s k).val) ≠ (s k).val) ∧ (∀ k, M.mem (s k).val X) ∧
        V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
        (∃ ne : Nonempty {x : M.Domain // M.mem x W},
          Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) ∧
        M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
        (∀ k, M.mem (s k).val Y) ∧
        ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
          ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨rank, _, seed, cut, fn, exactGraph⟩ := restriction
  have restrict (x : ((hod_model_l Z)).Domain) (hx : M.mem x.val V) :
      M.mem (identify (f x.val)) X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (identify (f x.val)) F := by
    obtain ⟨y, hy, edge⟩ := fn.2.2 x.val ((cut x.val).mpr ⟨hx, x.property⟩)
    have eq := ((exactGraph x.val y).mp edge).2.2
    exact eq ▸ ⟨hy, edge⟩
  have seedV := ((cut κ).mp seed).1
  obtain ⟨j, elemJ, inj, image, s, G, δ, W, Y, D, fixed, ord, next, increasing, moves, orbit,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, bits, canonical, growth⟩ :=
    sharp4HOD_background_canonical_real_of_embedding_l Z ZN wf bounded f elem identify classImage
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
  have code : HodCriticalOrbitCode_d Z ω j s G D :=
    ⟨fixed, ord, next, increasing, ⟨Y, graph⟩, orbit, bits, canonical⟩
  exact ⟨j, elemJ, inj, image, s, G, δ, W, Y, D, code, moves, insideX,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, growth⟩

/-- 两个独立闭合秩截段各自运行原背景构造，并给出嵌入、轨道、整图和实数的同一性。 -/
theorem sharp4HOD_closed_ranks_code_coherence_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω κ μ α V X F β W U P : M.Domain} (hw : M.IsOmega ω)
    (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ)
    (ordinal' : M.IsOrdinal μ) (moved' : identify (f μ) ≠ μ)
    (left : HodClosedRankRestriction_d Z κ α V X F (fun x => identify (f x)))
    (right : HodClosedRankRestriction_d Z μ β W U P (fun x => identify (f x))) :
    ∃ (j j' : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain) (s t : Nat → ((hod_model_l Z)).Domain) (G J D E : M.Domain),
      Pe_d j ∧ Pe_d j' ∧
      (∀ x, (j x).val = identify (f x.val)) ∧ (∀ x, (j' x).val = identify (f x.val)) ∧
      HodCriticalOrbitCode_d Z ω j s G D ∧ HodCriticalOrbitCode_d Z ω j' t J E ∧
      (∀ k, M.mem (s k).val X) ∧ (∀ k, M.mem (t k).val U) ∧
      j = j' ∧ s = t ∧ G = J ∧ D = E := by
  obtain ⟨j, elemJ, _, imageJ, s, G, _, _, _, D, codeG, _, insideX, _⟩ :=
    sharp4HOD_closed_rank_canonical_real_l Z ZN wf bounded f elem identify classImage
      membership hw ordinal moved left
  obtain ⟨j', elemJ', _, imageJ', t, J, _, _, _, E, codeJ, _, insideU, _⟩ :=
    sharp4HOD_closed_rank_canonical_real_l Z ZN wf bounded f elem identify classImage
      membership hw ordinal' moved' right
  have equal := HodCriticalOrbitCode_d.eq_l Z hw wf codeG codeJ
    (fun x => (imageJ x).trans (imageJ' x).symm)
  exact ⟨j, j', s, t, G, J, D, E, elemJ, elemJ', imageJ, imageJ',
    codeG, codeJ, insideX, insideU, equal⟩

/-- 从实际局部图迹同时产生闭合秩截段和规范全 HOD 实数。 -/
theorem sharp4HOD_closed_orbit_canonical_real_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {ω κ : M.Domain} (hw : M.IsOmega ω) (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ)
    (trace : HodBoundedOrbitGraph_d Z κ (fun x => identify (f x))) :
    ∃ α V X F : M.Domain,
      HodClosedRankRestriction_d Z κ α V X F (fun x => identify (f x)) ∧
      ∃ j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain,
        Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
        ∃ (s : Nat → ((hod_model_l Z)).Domain) (G δ W Y D : M.Domain),
          HodCriticalOrbitCode_d Z ω j s G D ∧
          (∀ k, identify (f (s k).val) ≠ (s k).val) ∧ (∀ k, M.mem (s k).val X) ∧
          V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem G W ∧
          (∃ ne : Nonempty {x : M.Domain // M.mem x W},
            Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) ∧
          M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
          (∀ k, M.mem (s k).val Y) ∧
          ∃ b, HodCriticalNativeCode_d Z ω hod_critical_step_query_l b ∧ M.mem b D ∧
            ∀ k, M.mem b D ↔ M.mem (s k).val (identify (f (s k).val)) := by
  obtain ⟨α, V, X, F, rank, limit, seed, cut, fn, exactGraph⟩ :=
    (sharp4HOD_closed_orbit_restriction_iff_l Z ZN wf f elem identify classImage membership
      ordinal moved).mp trace
  have restriction : HodClosedRankRestriction_d Z κ α V X F (fun x => identify (f x)) :=
    ⟨rank, limit, seed, cut, fn, exactGraph⟩
  exact ⟨α, V, X, F, restriction,
    sharp4HOD_closed_rank_canonical_real_l Z ZN wf bounded f elem identify classImage membership
      hw ordinal moved restriction⟩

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
  obtain ⟨α, V, X, F, restriction, j, elemJ, inj, image, s, G, δ, W, Y, D, code, moves, insideX,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, growth⟩ :=
    sharp4HOD_closed_orbit_canonical_real_l Z ZN wf bounded f elem identify classImage membership
      hw ordinal moved trace
  exact ⟨α, V, X, F, restriction.rank, restriction.limit, restriction.seed, restriction.cut,
    restriction.fn, restriction.exactGraph, j, elemJ, inj, image, s, G, δ, W, Y, D,
    code.fixed, code.ordinal, code.next, code.increasing, moves, insideX, code.orbit,
    rankW, limitW, gW, reflect, transY, subY, graph, insideY, code.read, growth⟩

end YesMetaZFC.SetTheory.InnerModel
