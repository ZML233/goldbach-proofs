import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.DevlinInternalCandidate
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullCoordinateTail

/-! # Devlin V.2.16 的内部最小层与实际共尾坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ sharp_devlin_internal_hull_cofinal_l
    {ω α θ C H E b c R : M.Domain} {hn : Nonempty {x // M.mem x C}}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal α) (layer : Jh_value_d α C) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (HC : M.MemberSubset H C)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (maps : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω c C H)
    (minimal : ∀ β, M.mem β α → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β) :
    ∃ X, SharpOrdinalHull_d hn (⟨b, bC⟩ : (rt_model_l C hn).Domain) H X ∧
      SharpHullCofinal_d X H ∧ SharpTermCofinal_d hn H := by
  let N := rt_model_l C hn
  let bottom : N.Domain := ⟨b, bC⟩
  have trC := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    exact inc.1.2 i hi x ix
  have ne : ∃ x, M.mem x H := by
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, hx, _⟩ := enum.1.1.2.2 i hi
    exact ⟨x, hx⟩
  have next (x : M.Domain) (hx : M.mem x H) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain_dep ⟨i, hi, ix⟩ := enum.2 x hx
    obtain_dep ⟨j, hj, ij⟩ := reg.isLimitOrdinal.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := enum.1.1.2.2 j hj
    exact ⟨y, hy, inc.2 i hi j hj ij x y ix jy⟩
  obtain_dep ⟨X, shell⟩ := sharp_ordinal_hull_exists_l Z hw standard lim.1 layer bottom HC
  have cofinal : SharpHullCofinal_d X H := by
    intro x hx ox
    apply Classical.byContradiction
    intro bounded
    let a : N.Domain := ⟨x, shell.subset _ hx⟩
    have defined := (sharp_definable_blocks_l
      (fun y : N.Domain => M.mem y.val b) (fun y : N.Domain => M.mem y.val H) a).mpr
      ((shell.generated a).mp hx)
    obtain_dep ⟨n, p, φ, seeds, unique⟩ := defined
    have onlyH (i : Fin n) : M.mem (p i).val H := (seeds i).resolve_left (empty (p i).val)
    obtain_dep ⟨t, ht, above⟩ := sharp_finite_upper_l (ZF.modelsKP Z) ord ne next (fun i => (p i).val) onlyH
    obtain_dep ⟨i, _, it⟩ := enum.2 t ht
    let d : N.Domain := ⟨t, HC _ ht⟩
    obtain_dep ⟨P, lower⟩ := sharp_ordinal_hull_exists_l Z hw standard lim.1 layer d (U := b)
      (fun y hy => (empty y hy).elim)
    have defLow : SharpDefinableFrom_d (fun y : N.Domain => M.mem y.val d.val ∨ M.mem y.val b) a :=
      ⟨n, p, φ, fun j => Or.inl (above j), unique⟩
    have xP := (lower.generated a).mpr ((sharp_definable_blocks_l _ _ a).mp defLow)
    obtain_dep ⟨D, β, βα, hD, xd, ψ, dRead⟩ := sharp_earlier_jensen_from_parameter_l (ZF.models_kpi_l Z) lim layer a
    have Dp : M.mem D.val P := by
      let ρ : Env N 1 := ⟨fun _ => a, fun _ => a⟩
      obtain_dep ⟨Y, hy, witness⟩ := lower.witness ψ ρ (fun _ => xP) ⟨D, (dRead D).mpr rfl⟩
      exact (dRead Y).mp witness ▸ hy
    obtain_dep ⟨V, G, cut, bij, vi⟩ := sharp_regular_coordinate_tail_l Z reg enum inc it
    have trD := jh_value_transitive_l (ZF.models_kpi_l Z) hD
    have cover : M.MemberSubset V D.val := by
      intro y hy
      have yH := ((cut y).mp hy).1
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord y yH) ox with eq | lt | gt
      · exact eq.symm ▸ xd
      · exact trD x xd y lt
      · exact (bounded ⟨y, yH, gt⟩).elim
    obtain_dep ⟨d₀, S, raw, rel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := D.val) ⟨x, xd⟩
    have dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ D.val S := ⟨raw, rel⟩
    have restricted : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ D.val V :=
      maps.restrict_l Z hw src dst trC trD (fun y hy => ((cut y).mp hy).1) cover
        (by
          intro y z j hy hz yz map action low
          obtain_dep ⟨e, elem, read⟩ := sharp_devlin_graph_native_l Z hw src hn map
          apply (read D D).mpr
          apply lower.fixed_l elem _ (fun w wb => (empty w.val wb).elim) D Dp
          intro w wt
          apply (read w w).mp
          apply low w.val
          rcases ((cut y).mp hy).2 with eq | ty
          · exact eq ▸ (show M.mem w.val t from wt)
          · exact (ord y ((cut y).mp hy).1).transitive t ty w.val wt)
    exact minimal β βα ⟨lim.1.mem βα, D.val, V, G, d₀, S, hD, dst, cover, bij, vi, restricted⟩
  exact ⟨X, shell, cofinal, (shell.term_cofinal_iff_l (ZF.modelsKP Z) empty ord ne next
    (maps.native_l Z hw src hn)).mp cofinal⟩

/-- 在模型内最小候选上取纯尾壳。后继下降和有界壳反证都限制其原实际移位图，
    因而凝聚后的枚举共尾，同时给出原枚举与坍塌图的复合方程。 -/
theoremₛ sharp_devlin_internal_minimal_cofinal_collapse_l {ω θ α : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (oα : M.IsOrdinal α) (initial : Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ α) :
    ∃ a A U L b X β B F δ V G c R, M.IsLimitOrdinal a ∧ Jh_value_d a A ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c A R ∧ Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω c A U ∧
      (∀ p, M.mem p a → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ p) ∧
      ∃ ha : Nonempty {x // M.mem x A}, ∃ hb : M.mem b A,
        M.MemberSubset U A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L θ U ∧
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) L θ ∧
        SharpTailMoves_d (fun x : (rt_model_l A ha).Domain => M.mem x.val U) ∧
        (∀ x, ¬ M.mem x b) ∧
        SharpOrdinalHull_d ha (⟨b, hb⟩ : (rt_model_l A ha).Domain) U X ∧
        SharpHullCofinal_d X U ∧ SharpTermCofinal_d ha U ∧
        J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
        (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ ∧
        (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x L ∧ Rd_entry_d x y F) ∧
        M.IsCofinalSubset V δ := by
  obtain_dep ⟨a, candidate, least⟩ := sharp_devlin_internal_minimum_l Z oα initial
  obtain_dep ⟨oa, A, U, L, c, R, stage, src, sub, bij, increasing, maps⟩ := candidate
  have inhabited := src.1.2.1
  let ha : Nonempty {x // M.mem x A} := inhabited.elim fun x hx => ⟨⟨x, hx⟩⟩
  let N := rt_model_l A ha
  have slides := maps.native_l Z hw src ha
  have trA := jh_value_transitive_l (ZF.models_kpi_l Z) stage
  have nonempty : ∃ x, M.mem x U := by
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, xu, _⟩ := bij.1.1.2.2 i hi
    exact ⟨x, xu⟩
  have limit : M.IsLimitOrdinal a := by
    rcases oa.classify Z.1 with empty | ⟨p, op, step⟩ | lim
    · obtain_dep ⟨x, xu⟩ := nonempty
      exact (jh_zero_l (ZF.models_kpi_l Z) empty stage x (sub x xu)).elim
    · obtain_dep ⟨D, old⟩ := jh_value_exists_l (ZF.models_kpi_l Z) p
      have subD := sharp_tail_subset_predecessor_jensen_l Z hw op step stage old
        reg.isLimitOrdinal sub bij increasing slides
      obtain_dep ⟨x, xu⟩ := nonempty
      obtain_dep ⟨d, S, raw, rel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := D) ⟨x, subD x xu⟩
      have dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d D S := ⟨raw, rel⟩
      let prev : N.Domain := ⟨D, jh_value_mem_l (ZF.models_kpi_l Z) step.predecessor_mem old stage⟩
      have restricted : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω d D U :=
        maps.restrict_l Z hw src dst trA (jh_value_transitive_l (ZF.models_kpi_l Z) old) (fun _ hx => hx) subD
          (by
            intro s t j hs ht st map action low
            obtain_dep ⟨e, elem, read⟩ := sharp_devlin_graph_native_l Z hw src ha map
            exact (read prev prev).mpr (sharp_predecessor_jensen_fixed_l (ZF.models_kpi_l Z) op step stage old elem))
      exact (least p step.predecessor_mem ⟨op, D, U, L, d, S, old, dst, subD, bij, increasing,
        restricted⟩).elim
    · exact lim
  obtain_dep ⟨b, hb, min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  have empty (x : M.Domain) : ¬ M.mem x b := fun h => min x (trA b hb x h) h
  obtain_dep ⟨X, shell, hullCofinal, termCofinal⟩ :=
    sharp_devlin_internal_hull_cofinal_l (hn := ha) Z hw standard limit stage hb empty sub
      src reg bij increasing maps least
  obtain_dep ⟨β, B, F, δ, V, G, level, iso, ord, height, bijG, incG, graph, cofinal⟩ :=
    shell.collapse_coordinates_l Z oa stage reg.isLimitOrdinal bij increasing
  exact ⟨a, A, U, L, b, X, β, B, F, δ, V, G, c, R, limit, stage, src, maps, least,
    ha, hb, sub, bij, increasing, slides, empty, shell, hullCofinal, termCofinal, level, iso,
    ord, height, bijG, incG, graph, cofinal.mp hullCofinal⟩

end YesMetaZFC.SetTheory.InnerModel
