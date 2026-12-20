import Conjectures.YesMetaSetTheory.NeemanLimitBranchCopy.BranchPullback
import Conjectures.YesMetaSetTheory.NeemanLimitBranchCopy.CofinalCopyLegs

/-! # Neeman §2 的背景枝复制极限

先沿背景良基枝构造传递极限。源树的相关阶段通过复制图和背景入腿映到
该极限。把这些复合腿扩到整枝，再构造源树的良基极限与末端复制图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_pullback_leg_d / it_pullback_leg_m (φ copies P i f) in M using Z.1 :=
  ⟪∃ ξ π g, rd_entry0_sat_l(i, ξ, φ) ∧ rd_entry0_sat_l(i, π, copies) ∧
    rd_entry0_sat_l(ξ, g, P) ∧ it_comp_sat_l(π, g, f)⟫

/-- 从 Neeman §2 条件 (2)、(3)、(5)、(6) 和实际背景良基枝构造原枝及两边的
传递极限。Diagram 5 的两条复合路径给出同一张集合图。 -/
theoremₛ It_tree_d.copy_limit_from_branch_l {ω α T Q G E c₀ θ U Q' G' E' d₀ S φ copies c}
    (source : It_tree_d Z ω c₀ α T Q G E)
    (target : It_tree_d Z ω d₀ θ U Q' G' E')
    (hα : M.IsLimitOrdinal α)
    (inside : M.MemberSubset S α)
    (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (monotone : ∀ i j ξ η, M.mem i j → Rd_entry_d i ξ φ → Rd_entry_d j η φ →
      ξ = η ∨ M.mem ξ η)
    (treeOrder : ∀ i j ξ η, M.mem i j → Rd_entry_d i ξ φ → Rd_entry_d j η φ →
      (Rd_entry_d i j T ↔ Rd_entry_d ξ η U))
    (rows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) copies) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) S copies)
    (copy : ∀ i ξ π a X R d Y V, Rd_entry_d i ξ φ → Rd_entry_d i π copies →
      Rd_entry_d i a Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X R → Rd_entry_d ξ d Q' → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V →
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X Y π)
    (squares : ∀ i j ξ η π ψ f g, M.mem i j → Rd_entry_d i ξ φ → Rd_entry_d j η φ →
      Rd_entry_d i π copies → Rd_entry_d j ψ copies → It_map_d G i j f → It_map_d G' ξ η g →
      ∀ x y t u, Rd_entry_d x y f → Rd_entry_d x t π → Rd_entry_d t u g → Rd_entry_d y u ψ)
    (well : It_wf_branch_d Z ω θ U Q' G' c) :
    ∃ b a X V K d N W P σ,
      It_wf_branch_d Z ω α T Q G b ∧
      (∀ i, M.mem i b ↔ ∃ j ξ, Rd_entry_d i j T ∧ Rd_entry_d j ξ φ ∧ M.mem ξ c) ∧
      (∀ i ξ, Rd_entry_d i ξ φ → (M.mem i b ↔ M.mem ξ c)) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) a X V ∧ M.TransitiveSet X ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω b Q G a X V K ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧ M.TransitiveSet N ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω c Q' G' d N W P ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X N σ ∧
      ∀ i ξ π f g, Rd_entry_d i ξ φ → Rd_entry_d i π copies →
        Rd_entry_d i f K → Rd_entry_d ξ g P →
        ∃ u, It_comp_d π g u ∧ It_comp_d f σ u := by
  obtain_dep ⟨branch, L₂, A₂, p₂, H₂, V₂, q₂, c₂, C₂, R₂, _, sys₂, elem₂, lim₂, model₂, wf₂⟩ := well
  obtain_dep ⟨b, pulled, closure, trace⟩ := branch.pullback_surjection_l Z source.diagram.order
    target.diagram.order inside cofinal indices onto monotone treeOrder
  obtain_dep ⟨k, hk⟩ := hα.2.1
  obtain_dep ⟨i, hi, _⟩ := pulled.cofinal k hk
  obtain_dep ⟨_, ξ, _, _, hξ⟩ := (closure i).mp hi
  obtain_dep ⟨dξ, Xξ, Rξ, rowξ, modelξ⟩ := target.diagram.model_l Z (branch.subset ξ hξ)
  obtain_dep ⟨d, N, W, P, _, _, cone, _, mn, tn, _, _, _, _, _, _⟩ :=
    it_limit_model_l Z target.diagram branch.subset sys₂ elem₂ lim₂ model₂ wf₂
      hξ rowξ modelξ (target.sources ξ dξ rowξ)
  obtainₛ C, members := ⟪i ∈ S | i ∈ b⟫
  have above j (hj : M.mem j b) : ∃ l, M.mem l C ∧ Rd_entry_d j l T := by
    obtain_dep ⟨l, η, jl, image, hη⟩ := (closure j).mp hj
    exact ⟨l, (members l).mpr ⟨indices.input_mem_of_pairMember image, (trace l η image).mpr hη⟩, jl⟩
  have compose {j η π g a Y R} (image : Rd_entry_d j η φ) (row : Rd_entry_d j π copies)
      (leg : Rd_entry_d η g P) (ha : Rd_entry_d j a Q) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a Y R) :
      ∃ f, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d Y N f ∧ It_comp_d π g f := by
    obtain_dep ⟨dη, Yη, Rη, rowη, modelη⟩ := target.diagram.model_l Z
      (indices.output_mem_of_pairMember image)
    exact it_comp_elementary_l Z (copy j η π a Y R dη Yη Rη image row ha model rowη modelη)
      (cone.elementary η g dη Yη Rη leg rowη modelη)
  obtainₛ D, hd, P₀, fn, entries := ⟪j ∈ C ↦ f | It_pullback_leg_d(φ, copies, P, j, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro j hj
    obtain_dep ⟨hjS, hjb⟩ := (members j).mp hj
    obtain_dep ⟨η, _, image⟩ := indices.2.2 j hjS
    obtain_dep ⟨π, row⟩ := (domain j).mp hjS
    obtain_dep ⟨g, leg⟩ := (cone.domain η).mp ((trace j η image).mp hjb)
    obtain_dep ⟨a, Y, R, ha, model⟩ := source.diagram.model_l Z (pulled.subset j hjb)
    obtain_dep ⟨f, _, cmp⟩ := compose image row leg ha model
    exact ⟨f, η, π, g, image, row, leg, cmp⟩
  case unique =>
    intro j _ f f' left right
    obtain_dep ⟨η, π, g, image, row, leg, cmp⟩ := left
    obtain_dep ⟨η', π', g', image', row', leg', cmp'⟩ := right
    have sameIndex := indices.1.2 j η η' image image'
    subst η'
    have sameCopy := rows.2 j π π' row row'
    subst π'
    have sameLeg := cone.function.2 η g g' leg leg'
    subst g'
    exact cmp.unique_l Z.1 cmp'
  have sparseLegs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d N W P₀ := by
    refine ⟨cone.model, fn.1, fn.2.1, ?_, ?_⟩
    · intro j f a Y R hf ha model
      obtain_dep ⟨_, η, π, g, image, row, leg, cmp⟩ := (entries j f).mp hf
      obtain_dep ⟨f', map, cmp'⟩ := compose image row leg ha model
      exact (cmp.unique_l Z.1 cmp').symm ▸ map
    · intro j l f u v hf hu hv x y z xy yz
      have edge := source.diagram.map_bound_l Z hf
      rcases source.diagram.order.forward j l edge with rfl | jl
      · have sameLeg := fn.1.2 j u v hu hv
        have samePoint := source.diagram.identity j f hf x y xy
        subst v y
        exact yz
      · obtain_dep ⟨_, η, π, g, image, row, leg, cmp⟩ := (entries j u).mp hu
        obtain_dep ⟨_, ζ, ψ, h, image', row', leg', cmp'⟩ := (entries l v).mp hv
        have up := (treeOrder j l η ζ jl image image').mp edge
        obtain_dep ⟨p, hp⟩ := target.diagram.map_l Z up
        obtain_dep ⟨a, Y, R, ha, my⟩ := source.diagram.model_l Z (source.diagram.order.bound j l edge).1
        obtain_dep ⟨a', Y', R', ha', my'⟩ := source.diagram.model_l Z (source.diagram.order.bound j l edge).2
        obtain_dep ⟨dη, Yη, Vη, hη, mη⟩ := target.diagram.model_l Z (target.diagram.order.bound η ζ up).1
        obtain_dep ⟨dζ, Yζ, Vζ, hζ, mζ⟩ := target.diagram.model_l Z (target.diagram.order.bound η ζ up).2
        have map := source.diagram.elementary j l f a Y R a' Y' R' hf ha ha' my my'
        have leftMap := copy j η π a Y R dη Yη Vη image row ha my hη mη
        have rightMap := copy l ζ ψ a' Y' R' dζ Yζ Vζ image' row' ha' my' hζ mζ
        have upperMap := target.diagram.elementary η ζ p dη Yη Vη dζ Yζ Vζ hp hη hζ mη mζ
        obtain_dep ⟨t, ht, xt⟩ := leftMap.1.1.2.2 x (map.1.1.input_mem_of_pairMember xy)
        obtain_dep ⟨w, _, tw⟩ := upperMap.1.1.2.2 t ht
        obtain_dep ⟨w', yw', wz⟩ := (cmp'.2 y z).mp yz
        have yw := squares j l η ζ π ψ f p jl image image' row row' hf hp x y t w xy xt tw
        have eq := rightMap.1.1.1.2 y w w' yw yw'
        exact (cmp.2 x z).mpr ⟨t, xt, cone.commute η ζ p g h hp leg leg' t w z tw (eq.symm ▸ wz)⟩
  obtain_dep ⟨P₁, full, agrees⟩ := pulled.complete_cofinal_legs_l Z source.diagram
    (fun j hj => ((members j).mp hj).2) above sparseLegs
  obtain_dep ⟨aᵢ, Xᵢ, Rᵢ, haᵢ, _⟩ := source.diagram.model_l Z (pulled.subset i hi)
  obtain_dep ⟨L, A, p, H, R, r, a, X, V, K, σ, sys, lim, mx, sourceCone, ready, map, _, law, order, wf⟩ :=
    it_embedding_limit_l Z source.omega source.diagram pulled hi haᵢ
      (source.sources i aᵢ haᵢ) mn full
  obtain_dep ⟨_, ep⟩ := ready
  have good : It_wf_branch_d Z ω α T Q G b :=
    ⟨pulled, L, A, p, H, R, r, a, X, V, order, sys,
      sys.elementary_l Z source.omega source.diagram pulled.subset order, lim, mx.1, wf⟩
  refine_pack ⟨b, a, X, V, K, d, N, W, P, σ, good, closure, trace, mx, ep.transitive, sourceCone,
    mn, tn, cone, map, ?_⟩
  intro j η π f g image row leftLeg rightLeg
  have hjb := (trace j η image).mpr ((cone.domain η).mpr ⟨g, rightLeg⟩)
  have hjC := (members j).mpr ⟨indices.input_mem_of_pairMember image, hjb⟩
  obtain_dep ⟨a₀, X₀, R₀, ha₀, m₀⟩ := source.diagram.model_l Z (pulled.subset j hjb)
  obtain_dep ⟨u, _, cmp⟩ := compose image row rightLeg ha₀ m₀
  have entry := (entries j u).mpr ⟨hjC, η, π, g, image, row, rightLeg, cmp⟩
  exact ⟨u, cmp, law j u f (agrees j u entry) leftLeg⟩

end YesMetaZFC.SetTheory.LargeCardinal
