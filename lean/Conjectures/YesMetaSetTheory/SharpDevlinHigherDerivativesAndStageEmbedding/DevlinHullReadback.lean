import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinHullLater
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailCoordinates

/-! # Devlin V.4.2 的同一坐标图和壳逆图

实际坐标图 `E` 通过原尾集历史 `H` 读取每个壳中的最小序数。将该判据
与同一行的逆坍塌比较，就得到 `G(γ) = E(i)`。每个后行坐标落入该后行
生成的壳，故同一个 `G` 固定它，并将它放在 `E(i)` 的严格上方。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 读取实际坐标图在一行上的值，同时保留同一个壳、坍塌图和逆图。
    后行坐标的固定及严格递增直接来自该逆图。

    `large` 由导集容量给出。坐标的载体界从内部项值本身读取。
-/
theoremₛ SharpTailHistory_d.devlin_hull_readback_l (ZC : M.Models ZFC)
    {ω κ θ U H i V c R b E a : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (above : M.mem ω κ) (layer : Jh_value_d κ C)
    (γ : ((rt_model_l C hn)).Domain) (ord : M.IsOrdinal γ.val) {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain}
    (elem : Pe_d e) (moved : e γ ≠ γ)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U H)
    (iV : Rd_entry_d i V H)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    (bC : M.mem b C) (empty : ∀ x, ¬ M.mem x b)
    (read : ∀ l y, Rd_entry_d l y E ↔ M.mem l θ ∧
      Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
        ω c C b γ.val H l y)
    (ia : Rd_entry_d i a E) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ X F G d S, SharpOrdinalHull_d hn γ V X ∧ Mc_iso_d X C F ∧
      Smem_d I d C S ∧ M.IsSetBijectionFromTo I G C X ∧ Smap_d I ω d d C C G ∧
      (∀ x y, Rd_entry_d x y G ↔ Rd_entry_d y x F) ∧ ¬ M.mem γ.val X ∧
      ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val F) ∧
        (j γ).val = a ∧ (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → j x = x) ∧
        M.IsOrdinal a ∧ M.mem γ.val a ∧ M.mem a X ∧ Rd_entry_d γ.val a G ∧
        (∀ x, M.mem x X → M.mem x a → M.mem x γ.val) ∧
        ∀ l W, M.mem i l → Rd_entry_d l W H →
          (∀ x, M.mem x W → Rd_entry_d x x G ∧
            ∃ A T P, McOrdinalSection_d I X F x x A T P ∧ M.IsWellOrderType I T A x) ∧
          ∃ Y, SharpOrdinalHull_d hn γ W Y ∧ M.MemberSubset Y X ∧
            (∀ x, M.mem x Y → Rd_entry_d x x G) ∧
            ∀ y, Rd_entry_d l y E → M.mem y Y ∧ M.mem a y ∧ Rd_entry_d y y G := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  let bottom : ((rt_model_l C hn)).Domain := ⟨b, bC⟩
  have readRow {l W y : M.Domain} (lW : Rd_entry_d l W H) (ly : Rd_entry_d l y E) :
      Sharp_hull_coordinate_d I ω c C b γ.val W y := by
    obtain ⟨W', lW', coordinate⟩ := ((read l y).mp ly).2
    have same := history.sequence.2.1.2 l W' W lW' lW
    exact same ▸ coordinate
  have inCarrier {W y : M.Domain}
      (coordinate : Sharp_hull_coordinate_d I ω c C b γ.val W y) :
      M.mem y C := by
    obtain ⟨B, _, evaluation⟩ := coordinate.2.2.1
    obtain ⟨a, i, n, s, l, P, r, _, _, _, _, value⟩ := evaluation
    rcases value with unique | ⟨_, eq⟩
    · exact unique.1
    · exact eq.symm ▸ bC
  obtain_dep ⟨X, F, G, d, S, shell, iso, code, bij, map, reverse, absent,
    j, elementary, graph, fixed, imageOrd, strict, inShell, image, least, later⟩ :=
      SharpTailHistory_d.devlin_hull_uncollapse_l ZC hw standard card above layer γ ord elem moved
        fixedLower fixedBase base history iV large
  have coordinate := shell.coordinate_l Z hw standard model tr bottom empty
    (j γ) imageOrd strict inShell least
  have same : (j γ).val = a := Sharp_hull_coordinate_d.unique_l Z coordinate (readRow iV ia)
  refine ⟨X, F, G, d, S, shell, iso, code, bij, map, reverse, absent,
    j, elementary, graph, same, fixed, same ▸ imageOrd, same ▸ strict,
    same ▸ inShell, same ▸ image, same ▸ least, ?_⟩
  intro l W il lW
  obtain_dep ⟨tailFixed, Y, child, subset, fixedChild⟩ := later l W il lW
  refine ⟨tailFixed, Y, child, subset, fixedChild, ?_⟩
  intro y ly
  have coordinateY := readRow lW ly
  let point : ((rt_model_l C hn)).Domain := ⟨y, inCarrier coordinateY⟩
  have yY : M.mem y Y :=
    (child.seed_value_iff_l Z hw standard model tr bottom empty point).mp coordinateY.2.2.1
  have diagonal := fixedChild y yY
  have higher : M.mem a y := same ▸
    ((iso.member (j γ).val y γ.val y (graph γ) ((reverse y y).mp diagonal)).mpr coordinateY.2.1)
  exact ⟨yY, higher, diagonal⟩

end YesMetaZFC.SetTheory.InnerModel
