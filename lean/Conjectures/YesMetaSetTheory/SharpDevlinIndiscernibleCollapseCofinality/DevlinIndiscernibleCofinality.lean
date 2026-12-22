import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleMinimum
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleRestriction
import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinCollapsedTails
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullCoordinateTail
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullEarlierJensen

/-! # Devlin V.2.16(b)：一般不可分辨元壳的共尾凝聚 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 壳的序数界给出由原坐标的有限前缀定义的更早层。该层中的尾列仍有
    原序型与实际不可分辨性，故最小候选上的壳共尾。 -/
private theoremₛ sharp_devlin_indiscernible_hull_cofinal_l
    {ω α θ H E b c R : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal α) (layer : Jh_value_d α C) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (HC : M.MemberSubset H C)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b H)
    (minimal : ∀ β, M.mem β α → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β) :
    ∃ X, SharpOrdinalHull_d hn (⟨b, bC⟩ : (rt_model_l C hn).Domain) H X ∧
      SharpHullCofinal_d X H ∧ SharpTupleIndiscernible_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) := by
  let bottom : (rt_model_l C hn).Domain := ⟨b, bC⟩
  have trC := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
    exact inc.1.2 i hi x ix
  have ne : ∃ x, M.mem x H := by
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, hx, _⟩ := en.1.1.2.2 i hi
    exact ⟨x, hx⟩
  have next (x : M.Domain) (hx : M.mem x H) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
    obtain_dep ⟨j, hj, ij⟩ := reg.isLimitOrdinal.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := en.1.1.2.2 j hj
    exact ⟨y, hy, inc.2 i hi j hj ij x y ix jy⟩
  have native : SharpTupleIndiscernible_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) :=
    sharp_devlin_indiscernible_native_l (hn := hn) Z hw trC src bC empty HC ord ind
  obtain_dep ⟨X, shell⟩ := sharp_ordinal_hull_exists_l Z hw standard lim.1 layer bottom HC
  refine ⟨X, shell, ?_, native⟩
  intro x hx ox
  apply Classical.byContradiction
  intro bounded
  let a : (rt_model_l C hn).Domain := ⟨x, shell.subset _ hx⟩
  obtain_dep ⟨D, β, βα, hD, xd, ψ, dRead⟩ := sharp_earlier_jensen_from_parameter_l (ZF.models_kpi_l Z) lim layer a
  have DX : M.mem D.val X := by
    let ρ : Env (rt_model_l C hn) 1 := ⟨fun _ => a, fun _ => a⟩
    obtain_dep ⟨Y, hy, witness⟩ := shell.witness ψ ρ (fun _ => hx) ⟨D, (dRead D).mpr rfl⟩
    exact (dRead Y).mp witness ▸ hy
  have defined := (sharp_definable_blocks_l
    (fun y : (rt_model_l C hn).Domain => M.mem y.val b) (fun y : (rt_model_l C hn).Domain => M.mem y.val H) D).mpr
    ((shell.generated D).mp DX)
  obtain_dep ⟨n, p, φ, seeds, unique⟩ := defined
  have onlyH (i : Fin n) : M.mem (p i).val H := (seeds i).resolve_left (empty (p i).val)
  obtain_dep ⟨t, ht, above⟩ := sharp_finite_upper_l (ZF.modelsKP Z) ord ne next (fun i => (p i).val) onlyH
  obtain_dep ⟨i, _, it⟩ := en.2 t ht
  obtain_dep ⟨V, G, cut, bij, vi⟩ := sharp_regular_coordinate_tail_l Z reg en inc it
  have trD := jh_value_transitive_l (ZF.models_kpi_l Z) hD
  have cover : M.MemberSubset V D.val := by
    intro y hy
    have yH := ((cut y).mp hy).1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord y yH) ox with eq | lt | gt
    · exact eq.symm ▸ xd
    · exact trD x xd y lt
    · exact (bounded ⟨y, yH, gt⟩).elim
  have later (j : Fin n) (y : M.Domain) (hy : M.mem y V) : M.mem (p j).val y := by
    rcases ((cut y).mp hy).2 with u | ty
    · exact u ▸ above j
    · exact (ord y ((cut y).mp hy).1).transitive t ty _ (above j)
  let nd : Nonempty {y // M.mem y D.val} := ⟨⟨x, xd⟩⟩
  have lower : SharpTupleIndiscernible_d (fun y : (rt_model_l D.val nd).Domain => M.mem y.val V) :=
    sharp_devlin_indiscernible_restrict_l (hn := hn) (ZF.modelsKP Z) trC ord native D trD nd
      (V := V) (fun y hy => ((cut y).mp hy).1) p onlyH later φ unique
  obtain_dep ⟨d, dD, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x, xd⟩
  have dEmpty (u : M.Domain) : ¬ M.mem u d := fun ud => least u (trD d dD u ud) ud
  obtain_dep ⟨f, R₀, model, rel⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := D.val) ⟨d, dD⟩
  have dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) f D.val R₀ := ⟨model, rel⟩
  have smaller := sharp_devlin_indiscernible_internal_l (hn := nd) Z hw standard trD dst dD dEmpty cover lower
  exact minimal β βα ⟨lim.1.mem βα, D.val, V, G, f, R₀, d, hD, dst, dD, dEmpty,
    cover, bij, vi, smaller⟩

/-- 同一原枚举沿实际凝聚图复合，在坍塌层共尾，并保持实际公式码的不可分辨性。 -/
theoremₛ sharp_devlin_indiscernible_cofinal_collapse_l
    {ω α θ H E b c R : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal α) (layer : Jh_value_d α C) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (HC : M.MemberSubset H C)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b H)
    (minimal : ∀ β, M.mem β α → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β) :
    ∃ X β B F δ V G d S q, SharpOrdinalHull_d hn (⟨b, bC⟩ : (rt_model_l C hn).Domain) H X ∧
      SharpHullCofinal_d X H ∧ J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
      (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      M.IsCofinalSubset V δ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d B S ∧ M.mem q B ∧
      (∀ x, ¬ M.mem x q) ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω d B q q V := by
  obtain_dep ⟨X, shell, hullCofinal, native⟩ := sharp_devlin_indiscernible_hull_cofinal_l (hn := hn)
    Z hw standard lim layer bC empty HC src reg en inc ind minimal
  obtain_dep ⟨β, B, F, δ, V, G, level, iso, oδ, height, bij, grows, rows, cofinal⟩ :=
    shell.collapse_coordinates_l Z lim.1 layer reg.isLimitOrdinal en inc
  have cofinalV := cofinal.mp hullCofinal
  have trB := jh_value_transitive_l (ZF.models_kpi_l Z) level.2
  let hb := iso.toMc_map_d.nonempty_l shell.nonempty
  let P := rt_model_l B hb
  have inhabited : ∃ x, M.mem x B := hb.elim fun x => ⟨x.val, x.property⟩
  obtain_dep ⟨q, qB, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  have qEmpty (x : M.Domain) : ¬ M.mem x q := fun xq => least x (trB q qB x xq) xq
  have VB : M.MemberSubset V B := fun x hx => ((height x).mp (cofinalV.2.1 x hx)).1
  obtain_dep ⟨lift, el, _, rel, tail⟩ := shell.projected_tails_l Z iso en bij rows hb
  have collapsed : SharpTupleIndiscernible_d (fun x : P.Domain => M.mem x.val V) := by
    intro n a b ha hb' ia ib φ closed z
    let ρ : Env P n := ⟨a, fun _ => z⟩
    let τ : Env P n := ⟨b, fun _ => z⟩
    exact (el φ closed ρ).trans ((native (lift ∘ a) (lift ∘ b)
      (fun i => (tail _).mp (ha i)) (fun i => (tail _).mp (hb' i))
      (fun i j ij => (rel _ _).mp (ia i j ij)) (fun i j ij => (rel _ _).mp (ib i j ij))
      φ closed (lift z)).trans (el φ closed τ).symm)
  obtain_dep ⟨d, S, model, read⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := B) ⟨q, qB⟩
  have target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d B S := ⟨model, read⟩
  have compare := sharp_devlin_indiscernible_internal_l (hn := hb) Z hw standard trB target qB qEmpty VB collapsed
  exact ⟨X, β, B, F, δ, V, G, d, S, q, shell, hullCofinal, level, iso, oδ, height, bij,
    grows, rows, cofinalV, target, qB, qEmpty, compare⟩

end YesMetaZFC.SetTheory.InnerModel
