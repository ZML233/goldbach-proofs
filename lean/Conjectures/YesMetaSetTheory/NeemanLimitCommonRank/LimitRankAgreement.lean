import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalBranch
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # Neeman §4.1 的共同秩层在极限处保持

沿共尾的后续节点，原秩层的层号及其以下的序数保持固定。
相对层级的初等性给出整层固定。实际直极限的覆盖性将它传到极限节点。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 沿实际共尾枝，固定层号和以下序数的共尾秩层证书保持到同一枝的传递极限。 -/
theoremₛ It_cone_d.fixed_common_rank_l {ω α T Q G B a c X R d N W P κ V}
    (hω : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (branch : It_branch_d α T B)
    (root : Rd_entry_d a c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) (hV : M.mem V X) (rank : Vr_d X κ V)
    (anchors : ∀ i, M.mem i B → ∃ k f b Y S,
      M.mem k B ∧ Rd_entry_d i k T ∧ It_map_d G a k f ∧ Rd_entry_d k b Q ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ Vr_d Y κ V ∧
      (∀ x, M.mem x κ → Rd_entry_d x x f) ∧ Rd_entry_d κ κ f) :
    ∀ r, Rd_entry_d a r P → M.mem V N ∧ Vr_d N κ V ∧
      Rd_entry_d κ κ r ∧ Rd_entry_d V V r ∧ ∀ x, M.mem x V → Rd_entry_d x x r := by
  obtainₛ A, addV := ⟪V ∪ {V}⟫
  obtainₛ K, addκ := ⟪A ∪ {κ}⟫
  have member x : M.mem x K ↔ (M.mem x V ∨ x = V) ∨ x = κ :=
    (addκ x).trans (or_congr (addV x) Iff.rfl)
  have rankTrans := rank.transitive_l tx hV
  have ordinals := rank.ordinal_subset_l Z tx hV
  have below {x y} (hx : M.mem x K) (hy : M.mem y x) : M.mem y V := by
    rcases (member x).mp hx with (hx | rfl) | rfl
    · exact rankTrans x hx y hy
    · exact hy
    · exact ordinals y hy
  have transK : M.TransitiveSet K := fun x hx y hy =>
    (member y).mpr (Or.inl (Or.inl (below hx hy)))
  have fixed : ∀ r, Rd_entry_d a r P → ∀ x, M.mem x K → Rd_entry_d x x r := by
    apply cone.fixed_l Z hω diagram branch root mx.1 mn tn
    intro i hi
    obtain_dep ⟨k, f, b, Y, S, hk, ik, af, row, my, ty, hVY, rankY, fixOrd, fixκ⟩ := anchors i hi
    have map := diagram.elementary a k f c X R b Y S af root row mx.1 my.1
    obtain_dep ⟨U, hUY, iV⟩ := map.1.1.2.2 V hV
    have rankU := (map.hierarchy_l Z hω tx ty mx my fixκ iV).mp rank
    have eq := rankU.unique_l Z ty hUY hVY rankY
    have fixV : Rd_entry_d V V f := eq ▸ iV
    have fixPoints := map.rank_fixed_l Z hω tx ty mx my fixκ fixOrd hV rank hVY rankY
    have fixK x (hx : M.mem x K) : Rd_entry_d x x f := by
      rcases (member x).mp hx with (hx | rfl) | rfl
      · exact fixPoints x hx
      · exact fixV
      · exact fixκ
    refine ⟨k, f, b, Y, S, hk, ik, af, row, my.1, transK, ?_, ?_⟩
    · exact fun x hx => ⟨x, fixK x hx⟩
    · intro x y hx xy z
      have xx := fixK x hx
      have eq := map.1.1.1.2 x y x xy xx
      subst y
      constructor
      · intro zx
        have hz := ((my.2 z x).mp zx).2.2
        exact ⟨z, hz, fixPoints z (below hx hz)⟩
      · rintro ⟨v, hv, vz⟩
        have vv := fixPoints v (below hx hv)
        have eq := map.1.1.1.2 v z v vz vv
        subst z
        exact (my.2 v x).mpr ⟨map.1.1.output_mem_of_pairMember vv,
          map.1.1.output_mem_of_pairMember xx, hv⟩
  intro r hr
  have map := cone.elementary a r c X R hr root mx.1
  have rV := fixed r hr V ((member V).mpr (Or.inl (Or.inr rfl)))
  have rκ := fixed r hr κ ((member κ).mpr (Or.inr rfl))
  exact ⟨map.1.1.output_mem_of_pairMember rV, (map.hierarchy_l Z hω tx tn mx mn rκ rV).mp rank,
    rκ, rV, fun x hx => fixed r hr x ((member x).mpr (Or.inl (Or.inl hx)))⟩

/-- 已有极限节点接收同一个秩层。末端映射从原树的映射表中读出。 -/
theoremₛ It_tree_core_d.limit_common_rank_l {ω c₀ α T Q G E β a c X R κ V}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
    (ha : M.mem a β) (aβ : Rd_entry_d a β T) (root : Rd_entry_d a c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (hV : M.mem V X) (rank : Vr_d X κ V)
    (literal : ∀ d, Rd_entry_d β d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (anchors : ∀ i, M.mem i β → Rd_entry_d i β T → ∃ k f b Y S,
      M.mem k β ∧ Rd_entry_d k β T ∧ Rd_entry_d i k T ∧ It_map_d G a k f ∧
      Rd_entry_d k b Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ Vr_d Y κ V ∧
      (∀ x, M.mem x κ → Rd_entry_d x x f) ∧ Rd_entry_d κ κ f) :
    ∃ d N W r, Rd_entry_d β d Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧ M.TransitiveSet N ∧ It_map_d G a β r ∧
      M.mem V N ∧ Vr_d N κ V ∧ Rd_entry_d κ κ r ∧ Rd_entry_d V V r ∧
      ∀ x, M.mem x V → Rd_entry_d x x r := by
  obtain_dep ⟨U, Q', G', E', B, d, N, W, P, short, row, branch, branchRead, cone, legRead, _,
    orderRead, modelRead, mapRead, _⟩ := tree.limit_prefix_read_l Z hβ lim
  obtain_dep ⟨N₀, W₀, mn, tn⟩ := literal d row
  obtain_dep ⟨eqN, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mn.1 cone.model
  subst N₀ W₀
  have root' := (modelRead a c).mpr ⟨ha, root⟩
  have anchors' i (hi : M.mem i B) : ∃ k f b Y S,
      M.mem k B ∧ Rd_entry_d i k U ∧ It_map_d G' a k f ∧ Rd_entry_d k b Q' ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ Vr_d Y κ V ∧
      (∀ x, M.mem x κ → Rd_entry_d x x f) ∧ Rd_entry_d κ κ f := by
    obtain_dep ⟨hiβ, iβ⟩ := (branchRead i).mp hi
    obtain_dep ⟨k, f, b, Y, S, hk, kβ, ik, af, hb, my, ty, hVY, rankY, fixOrd, fixκ⟩ :=
      anchors i hiβ iβ
    exact ⟨k, f, b, Y, S, (branchRead k).mpr ⟨hk, kβ⟩, (orderRead i k).mpr ⟨ik, hk⟩,
      (mapRead a k f).mpr ⟨hk, af⟩, (modelRead k b).mpr ⟨hk, hb⟩, my, ty, hVY, rankY, fixOrd, fixκ⟩
  obtain_dep ⟨r, hr⟩ := (cone.domain a).mp ((branchRead a).mpr ⟨ha, aβ⟩)
  have kept := cone.fixed_common_rank_l Z tree.omega short.diagram branch root' mx tx mn tn hV rank anchors' r hr
  exact ⟨d, N, W, r, row, mn, tn, ((legRead a r).mp hr).2, kept⟩

/-- 已越过比 ρ 大的标签时，非重叠条件给出共尾枝上层号及以下序数的固定性。 -/
theoremₛ It_tree_d.rho_branch_common_rank_l {ω c₀ α T Q G E B H a c X R d N W P q b ρ σ V}
    (tree : It_tree_d Z ω c₀ α T Q G E) (branch : It_branch_d α T B)
    (labels : It_rho_labels_d Z α H) (moves : It_rho_moves_d Z ω T Q G E B H)
    (ha : M.mem a B) (root : Rd_entry_d a c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X)
    (label : Rd_entry_d q ρ H) (higher : Rd_entry_d b σ H)
    (qb : M.mem q b) (ba : M.mem b a) (hρX : M.mem ρ X) (hV : M.mem V X) (rank : Vr_d X ρ V)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (anchors : ∀ i, M.mem i B → ∃ k e Y S,
      M.mem k B ∧ Rd_entry_d i k T ∧ Rd_entry_d a k T ∧ Rd_entry_d k e Q ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y S ∧ M.TransitiveSet Y ∧ M.mem V Y ∧ Vr_d Y ρ V) :
    ∀ r, Rd_entry_d a r P → M.mem V N ∧ Vr_d N ρ V ∧
      Rd_entry_d ρ ρ r ∧ Rd_entry_d V V r ∧ ∀ x, M.mem x V → Rd_entry_d x x r := by
  let diagram := tree.diagram
  let order := diagram.order
  have ρσ := labels.increasing q b ρ σ qb label higher
  have oρ := labels.ordinals q ρ label
  obtain_dep ⟨ρ₁, oρ₁, succρ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oρ
  have low : M.MemberSubset ρ₁ X := by
    intro x hx
    exact ((succρ x).mp hx).elim (tx ρ hρX x)
      (fun same => (Z.1.eq_of_same_members x ρ same).symm ▸ hρX)
  have step i j n f x (hi : M.mem i B) (hj : M.mem j B) (ai : a = i ∨ M.mem a i)
      (succ : M.SuccessorOf j n) (pred : It_pred_d T i j) (hf : It_map_d G i j f)
      (hx : M.mem x ρ₁) : Rd_entry_d x x f := by
    obtain_dep ⟨a', row⟩ := (diagram.model_domain i).mp (branch.subset i hi)
    obtain_dep ⟨Y, S, my, _⟩ := moves.stages i a' hi row
    obtain_dep ⟨_, κ, _, _, _, _, _, _, _, _, _, _, crit, _, lower, _⟩ :=
      moves.edge i j n a' Y S f hi hj succ pred row my hf
    have bi := ai.elim (fun eq => eq ▸ ba)
      (fun lt => (order.ordinal.mem (branch.subset i hi)).transitive a lt b ba)
    have earlier := lower b σ bi higher
    have ρx : M.mem x σ := ((succρ x).mp hx).elim
      ((labels.ordinals b σ higher).transitive ρ ρσ x)
      (fun same => (Z.1.eq_of_same_members x ρ same).symm ▸ ρσ)
    exact crit.fixed x (earlier x ρx)
  have fixed := tree.toIt_tree_core_d.fix_branch_ordinals_l Z branch ha root mx tx moves.stages oρ₁ low step
  apply cone.fixed_common_rank_l Z tree.omega diagram branch root mx tx mn tn hV rank
  intro i hi
  obtain_dep ⟨k, e, Y, S, hk, ik, ak, row, my, ty, hVY, rankY⟩ := anchors i hi
  obtain_dep ⟨f, hf⟩ := diagram.map_l Z ak
  exact ⟨k, f, e, Y, S, hk, ik, hf, row, my, ty, hVY, rankY,
    (fun x hx => fixed k f x hk hf ((succρ x).mpr (Or.inl hx))),
    fixed k f ρ hk hf succρ.predecessor_mem⟩

end YesMetaZFC.SetTheory.LargeCardinal
