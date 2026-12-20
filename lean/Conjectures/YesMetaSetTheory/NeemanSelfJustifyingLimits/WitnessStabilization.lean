import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.DropWitness
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead

/-! # Neeman §4.2 的见证序数稳定性

将同一条枝的见证值沿各腿送到实际的传递极限。极限中取像集的最小元，
沿树边的非增性迫使从最小值所在节点起所有值都由原迭代映射精确传输。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Lemma 4.2.8 用到的尾段等式，适用于原枝的任意实际传递极限。 -/
theoremₛ It_drop_witness_d.branch_stabilizes_l {ω α T Q G E Θ B d N W P}
    (witness : It_drop_witness_d Z ω α Q G E Θ) (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (inside : M.MemberSubset B α)
    (nonempty : ∃ i, M.mem i B)
    (literal : ∀ i c, M.mem i B → Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) :
    ∃ a, M.mem a B ∧ ∀ i j f θᵢ θⱼ, M.mem i B → M.mem j B → Rd_entry_d a i T →
      It_map_d G i j f → Rd_entry_d i θᵢ Θ → Rd_entry_d j θⱼ Θ → Rd_entry_d θᵢ θⱼ f := by
  have stage {i θ} (hi : M.mem i B) (hθ : Rd_entry_d i θ Θ) :
      ∃ c X R, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.mem θ X := by
    obtain_dep ⟨c, row⟩ := (diagram.model_domain i).mp (inside i hi)
    obtain_dep ⟨X, R, mx, _⟩ := literal i c hi row
    obtain_dep ⟨_, point, _⟩ := witness.inaccessible i c X R θ row mx hθ
    exact ⟨c, X, R, row, mx, point⟩
  obtainₛ Y, readY := ⟪y ∈ N | ∃ i ∈ B, ∃ θ g,
    rd_entry0_sat_l(i, θ, Θ) ∧ rd_entry0_sat_l(i, g, P) ∧ rd_entry0_sat_l(θ, y, g)⟫
  obtain_dep ⟨i₀, hi₀⟩ := nonempty
  obtain_dep ⟨θ₀, hθ₀⟩ := (witness.domain i₀).mp (inside i₀ hi₀)
  obtain_dep ⟨c₀, X₀, R₀, row₀, mx₀, point₀⟩ := stage hi₀ hθ₀
  obtain_dep ⟨f₀, hf₀⟩ := (cone.domain i₀).mp hi₀
  have leg₀ := cone.elementary i₀ f₀ c₀ X₀ R₀ hf₀ row₀ mx₀.1
  obtain_dep ⟨y₀, hy₀, val₀⟩ := leg₀.1.1.2.2 θ₀ point₀
  obtain_dep ⟨z, hz, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y₀, (readY y₀).mpr ⟨hy₀, i₀, hi₀, θ₀, f₀, hθ₀, hf₀, val₀⟩⟩
  obtain_dep ⟨_, a, ha, θₐ, fₐ, hθₐ, hfₐ, valₐ⟩ := (readY z).mp hz
  obtain_dep ⟨cₐ, Xₐ, Rₐ, rowₐ, mxₐ, pointₐ⟩ := stage ha hθₐ
  have legₐ := cone.elementary a fₐ cₐ Xₐ Rₐ hfₐ rowₐ mxₐ.1
  have stable {i θ g y} (hi : M.mem i B) (ai : Rd_entry_d a i T)
      (hθ : Rd_entry_d i θ Θ) (hg : Rd_entry_d i g P) (val : Rd_entry_d θ y g) :
      y = z := by
    obtain_dep ⟨c, X, R, row, mx, _⟩ := stage hi hθ
    have leg := cone.elementary i g c X R hg row mx.1
    obtain_dep ⟨e, he⟩ := diagram.map_l Z ai
    have atStage := diagram.elementary a i e cₐ Xₐ Rₐ c X R he rowₐ row mxₐ.1 mx.1
    obtain_dep ⟨t, ht, θt⟩ := atStage.1.1.2.2 θₐ pointₐ
    obtain_dep ⟨v, _, tv⟩ := leg.1.1.2.2 t ht
    have vz := legₐ.1.1.1.2 θₐ v z (cone.commute a i e fₐ g he hfₐ hg θₐ t v θt tv) valₐ
    rcases witness.nondecreasing a i θₐ θ e t he hθₐ hθ θt with eq | below
    · exact leg.1.1.1.2 θ y z val (eq.symm ▸ (vz ▸ tv))
    · have yz := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx target val (vz ▸ tv)).mp below
      have hy := leg.1.1.output_mem_of_pairMember val
      exact (minimal y ((readY y).mpr ⟨hy, i, hi, θ, g, hθ, hg, val⟩) yz).elim
  refine ⟨a, ha, ?_⟩
  intro i j f θᵢ θⱼ hi hj ai hf hθᵢ hθⱼ
  have aj := diagram.order.trans a i j ai (diagram.map_bound_l Z hf)
  obtain_dep ⟨ci, Xi, Ri, rowi, mi, pointi⟩ := stage hi hθᵢ
  obtain_dep ⟨cj, Xj, Rj, rowj, mj, pointj⟩ := stage hj hθⱼ
  obtain_dep ⟨fi, hfi⟩ := (cone.domain i).mp hi
  obtain_dep ⟨fj, hfj⟩ := (cone.domain j).mp hj
  have legi := cone.elementary i fi ci Xi Ri hfi rowi mi.1
  have legj := cone.elementary j fj cj Xj Rj hfj rowj mj.1
  obtain_dep ⟨vi, _, vali⟩ := legi.1.1.2.2 θᵢ pointi
  obtain_dep ⟨vj, _, valj⟩ := legj.1.1.2.2 θⱼ pointj
  have viz := stable hi ai hθᵢ hfi vali
  have vjz := stable hj aj hθⱼ hfj valj
  have edge := diagram.elementary i j f ci Xi Ri cj Xj Rj hf rowi rowj mi.1 mj.1
  obtain_dep ⟨t, ht, θt⟩ := edge.1.1.2.2 θᵢ pointi
  obtain_dep ⟨v, _, tv⟩ := legj.1.1.2.2 t ht
  have vz := legi.1.1.1.2 θᵢ v z (cone.commute i j f fi fj hf hfi hfj θᵢ t v θt tv) (viz ▸ vali)
  exact (legj.1.2 t θⱼ z (vz ▸ tv) (vjz ▸ valj)) ▸ θt

/-- 按原文条件 7 换源的任何后继节点，在该极限枝上都不超过稳定点。 -/
theoremₛ It_drop_witness_d.switches_bounded_l {ω c₀ α T Q G E Θ β S}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α) (limit : M.IsLimitOrdinal β)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (switches : ∀ s, M.mem s S →
      ∃ n k f θₖ θₛ y, M.SuccessorOf s n ∧ It_pred_d T k s ∧ It_map_d G k s f ∧
        Rd_entry_d k θₖ Θ ∧ Rd_entry_d s θₛ Θ ∧ Rd_entry_d θₖ y f ∧ M.mem θₛ y) :
    ∃ B a, (∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T) ∧
      M.mem a B ∧ ∀ s, M.mem s B → M.mem a s → ¬ M.mem s S := by
  let diagram := tree.diagram
  let order := diagram.order
  obtain_dep ⟨_, _, _, _, B, d, N, W, P, _, row, branch, read, cone, legs, _⟩ :=
    tree.limit_prefix_l Z hβ limit
  obtain_dep ⟨N₁, W₁, target, _⟩ := literal β d row
  obtain_dep ⟨eqN, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) target.1 cone.model
  subst N₁ W₁
  have fullCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P := by
    refine ⟨⟨cone.model, cone.function, cone.domain, ?_, ?_⟩, cone.cover⟩
    · intro i f c X R hf hc mx
      exact diagram.elementary i β f c X R d N W ((legs i f).mp hf).2 hc row mx cone.model
    · intro i j f g h hf hg hh x y z xy yz
      exact diagram.comp i j β f h g hf ((legs j h).mp hh).2 ((legs i g).mp hg).2 x y z xy yz
  have inside : M.MemberSubset B α := fun i hi => order.ordinal.transitive β hβ i ((read i).mp hi).1
  obtain_dep ⟨i, hi⟩ := limit.2.1
  obtain_dep ⟨j, hj, _⟩ := branch.cofinal i hi
  obtain_dep ⟨a, ha, stable⟩ :=
    witness.branch_stabilizes_l Z tree.omega diagram inside ⟨j, hj⟩ (fun i c _ => literal i c) target fullCone
  refine ⟨B, a, read, ha, ?_⟩
  intro s hs as' hsS
  obtain_dep ⟨_, k, f, θₖ, θₛ, y, _, pred, hf, hθₖ, hθₛ, val, below⟩ := switches s hsS
  have ks := diagram.map_bound_l Z hf
  obtain_dep ⟨hsβ, sβ⟩ := (read s).mp hs
  have hk := (read k).mpr ⟨limit.1.transitive s hsβ k pred.1, order.trans k s β ks sβ⟩
  have asEdge : Rd_entry_d a s T := by
    rcases order.chain a s β ((read a).mp ha).2 sβ with edge | back
    · exact edge
    rcases order.forward s a back with eq | lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ as')).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s ((limit.1.mem hsβ).transitive a as' s lt)).elim
  have ak : Rd_entry_d a k T := by
    rcases (pred.2 a).mp asEdge with eq | edge
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (eq.symm ▸ as')).elim
    · exact edge
  obtain_dep ⟨c, X, R, rowₖ, mx⟩ := diagram.model_l Z (inside k hk)
  obtain_dep ⟨b, Y, V, rowₛ, my⟩ := diagram.model_l Z (inside s hs)
  have map := diagram.elementary k s f c X R b Y V hf rowₖ rowₛ mx my
  have eq := map.1.1.1.2 θₖ θₛ y (stable k s f θₖ θₛ hk hs ak hf hθₖ hθₛ) val
  exact KP.mem_irrefl_d (ZF.modelsKP Z) θₛ (eq.symm ▸ below)

end YesMetaZFC.SetTheory.LargeCardinal
