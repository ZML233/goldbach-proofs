import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ShortHullSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChain

/-! # Stacking mice · κ 长小壳表的内部不变量

限制连续表到真实极限前段后，其值域仍为 κ 小。有向并保留全内部初等性。
不变量用模型自身的成员归纳证明，因此也适用于非标准背景中的实际序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule stacking_stage_size := Formula.satisfies_cardinalLessOrEqual_iff

set_predicate Stacking_short_hull_stage_d / stacking_short_hull_stage_m (ω κ c U R F i) in M using I :=
  ⟪∀ X, Rd_entry_d(i,X,F) →
    (stacking_stage_size(X,κ) ∧ Stacking_elementary_shell_d(ω,c,U,R,X)) ∧
    (∀ j ∈ i, ∀ Y, Rd_entry_d(j,Y,F) → Y ⊆ X)⟫

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 一个非空且递增的内部表若各项都是 κ 小初等壳，其实际并也是 κ 小初等壳。 -/
theoremₛ stacking_kunen_short_hull_union_l
    {ω κ c U R η Q F N : M.Domain}
    (hw : M.IsOmega ω) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c U R) (ord : M.IsOrdinal η) (index : M.MemberSubset η κ)
    (nonempty : ∃ i, M.mem i η) (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η Q)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F) (union : Cc_union_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F N)
    (stages : ∀ i X, Rd_entry_d i X F →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X κ ∧ Stacking_elementary_shell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c U R X) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N κ ∧ Stacking_elementary_shell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c U R N := by
  obtainₛ D,range := ⟪ranₛ(F)⟫
  have inD : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η D :=
    ⟨ff.1,ff.2.1,fun i hi => (ff.2.2 i hi).imp fun X h => ⟨(range X).mpr ⟨i,h.2⟩,h.2⟩⟩
  have onD : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η D :=
    fun X hx => ((range X).mp hx).imp fun i edge => ⟨ff.input_mem_of_pairMember edge,edge⟩
  have dSize :=
    ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) infinite.1.1 (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) index) inD onD
  have dUnion : M.IsUnionOf N D := fun x => (union x).trans
    ⟨fun ⟨i,X,edge,hx⟩ => ⟨X,(range X).mpr ⟨i,edge⟩,hx⟩,
      fun ⟨X,hX,hx⟩ => ((range X).mp hX).imp fun i edge => ⟨X,edge,hx⟩⟩
  obtain ⟨i,hi⟩ := nonempty
  obtain_dep ⟨A,_,iA⟩ := inD.2.2 i hi
  have directed X Y (xd : M.mem X D) (yd : M.mem Y D) :
      ∃ B, M.mem B D ∧ M.MemberSubset X B ∧ M.MemberSubset Y B := by
    obtain_dep ⟨j,jX⟩ := (range X).mp xd
    obtain_dep ⟨k,kY⟩ := (range Y).mp yd
    rcases ord.compare_eq_l (ZFC.models_zf_l C).1 (ff.input_mem_of_pairMember jX) (ff.input_mem_of_pairMember kY) with eq | jk | kj
    · subst k
      have eq := ff.1.2 j X Y jX kY
      subst Y
      exact ⟨X,xd,fun _ h => h,fun _ h => h⟩
    · exact ⟨Y,yd,mono j k X Y jk jX kY,fun _ h => h⟩
    · exact ⟨X,xd,fun _ h => h,mono k j Y X kj kY jX⟩
  refine ⟨ZFC.infinite_union_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw infinite dSize dUnion (fun X hx => ?_),?_⟩
  · obtain_dep ⟨j,jX⟩ := (range X).mp hx
    exact (stages j X jX).1
  · apply mh_elementary_union_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw model ⟨A,(range A).mpr ⟨i,iA⟩⟩ dUnion directed
    intro X hx
    obtain_dep ⟨j,jX⟩ := (range X).mp hx
    exact (stages j X jX).2

/-- 按已选定的实际后继函数递归，逐阶段证明壳的初等性、大小界和递增性。 -/
theoremₛ stacking_kunen_short_hull_stages_l
    {ω κ c U R A Q F step : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c U R)
    (baseSmall : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A κ) (baseElem : Stacking_elementary_shell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c U R A)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F κ Q)
    (first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → Rd_entry_d o A F)
    (next : ∀ i j X Y, M.SuccessorOf j i → Rd_entry_d i X F → Rd_entry_d j Y F → Rd_entry_d X Y step)
    (limit : ∀ j X, M.IsLimitOrdinal j → Rd_entry_d j X F →
      ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ Rd_entry_d i Y F ∧ M.mem x Y)
    (stepSpec : ∀ X Y, Rd_entry_d X Y step → Stacking_short_hull_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R X Y) :
    ∀ i, M.mem i κ → Stacking_short_hull_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R F i := by
  let φ : UnarySchema 6 := {
    code := closedₛ .imp (.mem .newest (.bound 5))
      (stacking_short_hull_stage_m (𝒞 := kpair_convention_l) (.bound 6) (.bound 5)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 6 := ⟨Fin.cases F (Fin.cases R (Fin.cases U (Fin.cases c
    (Fin.cases κ (fun _ => ω))))),fun _ => U⟩
  have sat i : φ.denote ρ i ↔
      (M.mem i κ → Stacking_short_hull_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R F i) := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      stacking_short_hull_stage_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1] <;> rfl
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ :=
    ⟨regular.isCardinal,ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (regular.isCardinal.1.transitive ω above)⟩
  let ord := regular.isCardinal.1
  intro i hi
  apply (sat i).mp ((ZF.mem_ind_l M (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))) φ ρ ?_ i) hi
  intro j ih
  apply (sat j).mpr
  intro hj X jX
  have earlier k (hk : M.mem k j) : Stacking_short_hull_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R F k :=
    (sat k).mp (ih k hk) (ord.transitive j hj k hk)
  rcases (ord.mem hj).classify (ZFC.models_zf_l C).1 with empty | ⟨k,_,succ⟩ | lim
  · have eq := ff.1.2 j A X (first j empty hj) jX
    subst X
    exact ⟨⟨baseSmall,baseElem⟩,fun k hk _ => (empty k hk).elim⟩
  · have hk := succ.predecessor_mem
    obtain_dep ⟨Y,_,kY⟩ := ff.2.2 k (ord.transitive j hj k hk)
    have known := earlier k hk Y kY
    rcases stepSpec Y X (next k j Y X succ kY jX) with grow | bad
    · refine ⟨grow.2.2,fun l hl T lT x hx => ?_⟩
      rcases (succ l).mp hl with lk | eq
      · exact grow.1 x (known.2 l lk T lT x hx)
      · have same := (ZFC.models_zf_l C).1.eq_of_same_members l k eq
        subst l
        have same := ff.1.2 k T Y lT kY
        subst T
        exact grow.1 x hx
    · exact (bad.1 known.1.1).elim
  · obtainₛ f,cut := ⟪F ↾ j⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
    have fn := cut.isSetFunctionFromTo ff (ord.transitive j hj)
    have union : Cc_union_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f X := fun x => (limit j X lim jX x).trans
      ⟨fun ⟨k,Y,hk,kY,hx⟩ => ⟨k,Y,(cut.2 k Y).mpr ⟨hk,kY⟩,hx⟩,
        fun ⟨k,Y,kY,hx⟩ => ⟨k,Y,((cut.2 k Y).mp kY).1,((cut.2 k Y).mp kY).2,hx⟩⟩
    have mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f := by
      intro k l Y T kl kY lT
      obtain_dep ⟨_,origK⟩ := (cut.2 k Y).mp kY
      obtain_dep ⟨hl,origL⟩ := (cut.2 l T).mp lT
      exact (earlier l hl T origL).2 k kl Y origK
    have stages k Y (kY : Rd_entry_d k Y f) :=
      (earlier k ((cut.2 k Y).mp kY).1 Y ((cut.2 k Y).mp kY).2).1
    have both := stacking_kunen_short_hull_union_l C hw infinite model (ord.mem hj)
      (ord.transitive j hj) lim.2.1 fn mono union stages
    exact ⟨both,fun k hk Y kY x hx => (limit j X lim jX x).mpr ⟨k,Y,hk,kY,hx⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
