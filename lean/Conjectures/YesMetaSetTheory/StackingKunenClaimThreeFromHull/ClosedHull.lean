import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # Stacking mice · Lemma 5.1 中小壳的短序列闭性

先把短序列与实际逆坍塌图复合。若复合图属于原壳，则沿同一张逆图拉回
整个序列。这个结论适用于外壳的任意有限理论片段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原壳中的实际复合图来自原序列。证明逐个拉回有序对，并用函数值
    公式的反射保证每个原坐标在拉回后仍有其原值。 -/
theoremₛ stacking_kunen_pull_sequence_l
    {ω κ δ f B U c d R S σ X : M.Domain}
    (hw : M.IsOmega ω) (trB : M.TransitiveSet B) (trU : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U σ)
    (fixed : ∀ i, M.mem i κ → Rd_entry_d i i σ)
    (range : ∀ x, M.mem x X ↔ ∃ a, Rd_entry_d a x σ)
    (short : M.MemberSubset δ κ) (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ B) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g δ X ∧
      (∀ i z, Rd_entry_d i z g ↔ ∃ a, Rd_entry_d i a f ∧ Rd_entry_d a z σ) ∧
      (M.mem g X → Rd_entry_d f g σ) := by
  have fGraph := fn0_of_function_l (ZF.modelsKP Z) ff
  have sGraph : Fn0_d B X σ := (fn0_of_function_l (ZF.modelsKP Z) map.1.1).retarget_l
    (fun a z e => (range z).mpr ⟨a,e⟩)
  obtain_dep ⟨g, comp⟩ := cp0_exists_l (ZF.modelsKP Z) fGraph sGraph
  let gf := fn0_function_l (ZF.modelsKP Z) comp.1
  have entries (i z : M.Domain) :
      Rd_entry_d i z g ↔ ∃ a, Rd_entry_d i a f ∧ Rd_entry_d a z σ :=
    comp.entry_l fGraph sGraph
  refine ⟨g,gf,entries,fun hgX => ?_⟩
  obtain_dep ⟨h,hg⟩ := (range g).mp hgX
  have hB := map.1.1.input_mem_of_pairMember hg
  have same : h = f := by
    apply Z.1.eq_of_same_members h f
    intro p
    constructor
    · intro hp
      obtain_dep ⟨q,_,pq⟩ := map.1.1.2.2 p (trB h hB p hp)
      have hq := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst pq hg).mp hp
      obtain_dep ⟨i,hi,z,_,pair⟩ := comp.1.1 q hq
      obtain_dep ⟨a,ia,az⟩ := (entries i z).mp ⟨q,pair,hq⟩
      obtain_dep ⟨j,b,_,_,code,ji,bz⟩ := map.kpair_preimage_l Z hw trB trU src dst pq pair
      have eqIndex := map.1.2 j i i ji (fixed i (short i hi))
      have eqValue := map.1.2 b a z bz az
      subst j
      subst b
      obtain_dep ⟨r,code',hr⟩ := ia
      exact kpair_unique_l M Z.1 code' code ▸ hr
    · intro hp
      obtain_dep ⟨i,hi,a,ha,pair⟩ := fGraph.1 p hp
      obtain_dep ⟨z,_,az⟩ := map.1.1.2.2 a ha
      have iz := (entries i z).mpr ⟨a,⟨p,pair,hp⟩,az⟩
      obtain_dep ⟨b,ib,bz⟩ :=
        map.value_preimage_l Z hw trB trU src dst (fixed i (short i hi)) hg gf.1 iz
      have eq := map.1.2 b a z bz az
      subst b
      obtain_dep ⟨r,code,hr⟩ := ib
      exact kpair_unique_l M Z.1 code pair ▸ hr
  exact same ▸ hg

/-- 原壳包含整个 κ 时，逆坍塌图固定低序数。短序列的闭性沿实际
    逆坍塌图传回传递载体，同时保留固定点和精确值域。 -/
theoremₛ stacking_kunen_collapse_closure_l
    {ω κ X B F U c d R S σ : M.Domain}
    (hw : M.IsOmega ω) (ordκ : M.IsOrdinal κ)
    (trB : M.TransitiveSet B) (trU : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U σ)
    (collapse : Mc_iso_d X B F)
    (reverse : ∀ x a, Rd_entry_d a x σ ↔ Rd_entry_d x a F)
    (contains : M.MemberSubset κ X)
    (closed : ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ X → M.mem f X) :
    M.MemberSubset κ B ∧ (∀ i, M.mem i κ → Rd_entry_d i i σ) ∧
      (∀ x, M.mem x X ↔ ∃ a, Rd_entry_d a x σ) ∧
      ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ B → M.mem f B := by
  have range (x : M.Domain) : M.mem x X ↔ ∃ a, Rd_entry_d a x σ :=
    ⟨fun hx => (collapse.function.2.1 x hx).imp fun a ha => (reverse x a).mpr ha.2,
      fun ⟨a,ha⟩ => (collapse.function.bound_l ((reverse x a).mp ha)).1⟩
  have fixed i (hi : M.mem i κ) : Rd_entry_d i i σ := by
    obtain_dep ⟨a,_,ia⟩ := collapse.function.2.1 i (contains i hi)
    have value := collapse.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trB ia
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) ordκ.transitive contains hi value
    subst a
    exact (reverse i i).mpr ia
  have incl : M.MemberSubset κ B := fun i hi =>
    (collapse.function.bound_l ((reverse i i).mp (fixed i hi))).2
  refine ⟨incl,fixed,range,fun δ f hδ ff => ?_⟩
  obtain_dep ⟨g,gf,_,pull⟩ :=
    stacking_kunen_pull_sequence_l Z hw trB trU src dst map fixed range (ordκ.transitive δ hδ) ff
  exact map.1.1.input_mem_of_pairMember (pull (closed δ g hδ gf))

/-- 将 Lemma 5.1 的指定初等壳坍塌为具有实际 κ 大小、短序列闭性
    及全内部初等逆图的传递小模型。 -/
theoremₛ stacking_kunen_closed_hull_collapse_l
    {ω κ U c R X d S : M.Domain}
    (hw : M.IsOmega ω) (ordκ : M.IsOrdinal κ) (trU : M.TransitiveSet U)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c U R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (contains : M.MemberSubset κ X) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X κ)
    (closed : ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ X → M.mem f X) :
    ∃ B F σ e T, M.TransitiveSet B ∧ Mc_iso_d X B F ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) e B T ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e c B U σ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) B κ ∧
      (∀ x a, Rd_entry_d a x σ ↔ Rd_entry_d x a F) ∧
      (∀ x, M.mem x X ↔ ∃ a, Rd_entry_d a x σ) ∧
      (∀ i, M.mem i κ → Rd_entry_d i i σ) ∧
      ∀ δ f, M.mem δ κ → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ B → M.mem f B := by
  obtain_dep ⟨B,F,σ,e,T,trB,collapse,inverse,reverse,src,map⟩ :=
    selem_collapse_l Z hw trU model sub elem
  obtain_dep ⟨incl,fixed,range,closedB⟩ := stacking_kunen_collapse_closure_l Z hw ordκ
    trB trU src model map collapse reverse contains closed
  obtain ⟨f,inj⟩ := small
  have smallB := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inverse.1 inj
  have count := ZF.equinumerous_of_cardinalLessOrEqual Z (kp_pair_l (ZF.modelsKP Z)) smallB
    (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) incl)
  exact ⟨B,F,σ,e,T,trB,collapse,src,map,count,reverse,range,fixed,closedB⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
