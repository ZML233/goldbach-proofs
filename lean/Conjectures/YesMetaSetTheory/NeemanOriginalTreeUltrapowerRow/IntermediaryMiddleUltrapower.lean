import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryCopyValues

/-! # 从已知良基的复制后继构造中介后继

扩张子在指定前驱源上产生实际有限支撑商。向原复制后继的初等图
反映良基性，随后坍塌这个商并构造实际超幂嵌入。两个箭头使用同一份
代表图，供严格下降分支中选择坍塌源 (K_\zeta) 时调用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从中介源和固定复制目标的商构造中介的传递超幂。返回的商、坍塌和常值图
    都是同一次构造的对象，可用于向中介复制时逐项比较代表。 -/
theoremₛ it_intermediary_middle_ultrapower_l
    {ω κ κ' K K' L L' X R Y S c d π O R₀ O' S₀ b b' σ F F'
      J' O₁ Z' A' p' T' V' q' C' W' e' P' m' g' i' j'}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (hκ : Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet O) (owner' : M.TransitiveSet O')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' S₀) (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω O R₀) (hωO : M.mem ω O) (hL : Rd_entry_d L L' σ) (hF : Rd_entry_d F F' σ)
    (ownerFamily : Em_source_d ω κ L O F) (ownerCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L O F)
    (agree : Ea_agree_d ω κ O X) (maps : Ea_maps_d ω κ X π σ)
    (family' : Em_source_d ω κ' L' Y F') (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y F')
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y S F' J' O₁ Z' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W') (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W')
    (wc' : Wc_graph_d C' W' g') (forward' : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e' m' C' P' g')
    (constants' : Ep_constants_d Y q' i') (comp' : It_comp_d i' g' j') :
    ∃ J O₀ Z₀ A p T V q C W e P RP m g i j k,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O₀ Z₀ A p T V ∧
      Di_limit_d A p T V q C W ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) m P RP ∧ M.TransitiveSet P ∧ Wc_graph_d C W g ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C P ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e m C P g ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X C i ∧ Ep_constants_d X q i ∧ It_comp_d i g j ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c m j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m m' P P' k ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ → Rd_entry_d f f' π →
        Ep_value_d q g a f x → Ep_value_d q' g' a' f' y → Rd_entry_d x y k) ∧
      ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j → Rd_entry_d x' y' j' →
        Rd_entry_d y y' k := by
  have family := ownerFamily.transfer_l agree
  have coherent := ownerCoherent.transfer_l Z agree
  obtain ⟨J, O₀, Z₀, A, p, T, V, q, e, C, W, system, limit, model, elementary⟩ :=
    ep_apply_l Z source ownerFamily ownerCoherent agree
  obtain ⟨τ, _, _, hτ, _, _, copy, _, _, pullWf⟩ :=
    ep_copy_l Z source target hm hn hπ hκ owner owner' h₀ h₁ hσ theory hωO hL hF
      family family' coherent coherent' maps system limit model system' limit' model'
  have wf' := wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) forward'.1.1) wc'
  obtain ⟨_, b₀, i, P, g, _, m, RP, j, hm₀, hi, constants, hP, wc, bij, pModel, forward, _, _, _, hj, read, _⟩ :=
    ep_collapse_l Z source family system limit model elementary (pullWf wf')
  obtain ⟨cb, _⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hm₀ hm
  subst b₀
  have comp : It_comp_d i g j := ⟨hj.1.1.1.1, fun x y => (read x y).trans
    ⟨And.right, fun ⟨z, xz, zy⟩ => ⟨hi.1.1.input_mem_of_pairMember xz, z, xz, zy⟩⟩⟩
  have ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c m j :=
    ⟨X, R, P, RP, J, O₀, Z₀, A, p, T, V, q, e, C, W, i, g,
      hm, pModel, system, limit, model, wc, bij, forward, hi, constants, hj, comp⟩
  obtain ⟨k, hk, values, square⟩ :=
    ep_intermediary_copy_collapse_l Z source target hm hn hπ hκ owner owner' h₀ h₁ hσ
      hωO hL hF family family' system limit system' limit' model pModel
      wc bij forward' hτ copy constants comp constants' comp'
  exact ⟨J, O₀, Z₀, A, p, T, V, q, C, W, e, P, RP, m, g, i, j, k, system, limit, model,
    pModel, hP, wc, bij, forward, hi, constants, comp, ultra, hk, values, square⟩

end YesMetaZFC.SetTheory.LargeCardinal
