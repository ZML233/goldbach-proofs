import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportGeneratorsFromRestriction
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportFactor
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportFactorCoordinates

/-! # 将 Claim 2 与 Claim 3 接到同一个全长超幂

在原目标传递模型中取得栈限制图。把 Claim 3 沿背景 π 写出的被测
算子逐边改写为这张内部图的行，再构造全长超幂、共尾生成元及进入栈像的因子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X Y : M.Domain} (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {x // M.mem x Y})
variable (ZX : ((rt_model_l X nx)).Models ZF) (ZN : ((rt_model_l Y ny)).Models ZF)

theoremₛ stacking_kunen_full_branch_l
    {ω c d R S π : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    {w κ lam A B a E Full : ((rt_model_l Y ny)).Domain}
    (κA : M.mem κ.val A.val) (shift : Rd_entry_d κ.val lam.val π) (above : ((rt_model_l Y ny)).mem κ lam)
    (image : Rd_entry_d A.val B.val π) (trA : M.TransitiveSet A.val)
    (fixed : ∀ i, M.mem i κ.val → Rd_entry_d i i π)
    (small : ∃ f : ((rt_model_l X nx)).Domain,
      ((rt_model_l X nx)).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZX)) f
        ⟨A.val, map.1.1.input_mem_of_pairMember image⟩ ⟨κ.val, map.1.1.input_mem_of_pairMember shift⟩)
    (oa : ((rt_model_l Y ny)).IsOrdinal a) (lev : Ja_value_d E a A)
    (wn : ((rt_model_l Y ny)).IsOmega w) (κlim : ((rt_model_l Y ny)).IsLimitOrdinal κ) (wlam : ((rt_model_l Y ny)).mem w lam)
    (limit : ((rt_model_l Y ny)).IsLimitOrdinal lam) (strong : ((rt_model_l Y ny)).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZN)) lam)
    (certRows : ∀ x y : ((rt_model_l Y ny)).Domain, Rd_entry_d x y Full ↔ ((rt_model_l Y ny)).mem x A ∧ ((rt_model_l Y ny)).MemberSubset x κ ∧
      ∃ z : ((rt_model_l Y ny)).Domain, Rd_entry_d x.val z.val π ∧ ∀ t, ((rt_model_l Y ny)).mem t y ↔ ((rt_model_l Y ny)).mem t z ∧ ((rt_model_l Y ny)).mem t lam) :
    ∃ j G D V R₀ T F p H h : ((rt_model_l Y ny)).Domain,
      (∀ x y : ((rt_model_l Y ny)).Domain, Rd_entry_d x y j ↔ ((rt_model_l Y ny)).mem x A ∧ Rd_entry_d x.val y.val π) ∧
      Dj_stock_d κ A G (fun f => ((rt_model_l Y ny)).mem f A) ∧
      ((rt_model_l Y ny)).IsCartesianProduct (kp_pair_l (ZF.modelsKP ZN)) D G lam ∧ Fn0_d D B V ∧
      (∀ t x : ((rt_model_l Y ny)).Domain, Rd_entry_d t x V ↔ ∃ f, ((rt_model_l Y ny)).mem f G ∧ ∃ ξ, ((rt_model_l Y ny)).mem ξ lam ∧
        KPair_d ((rt_model_l Y ny)) t f ξ ∧ ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g) ∧
      (∀ t u : ((rt_model_l Y ny)).Domain, Rd_entry_d t u R₀ ↔ ((rt_model_l Y ny)).mem t D ∧ ((rt_model_l Y ny)).mem u D ∧ Dj_ext_edge_d κ j t u) ∧
      Wc_map_d D R₀ T F ∧ Dj_real_d (ZF.modelsKP ZN) κ A lam lam B j A G T F ∧
      (∀ p q x y : ((rt_model_l Y ny)).Domain, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R₀ ↔ ((rt_model_l Y ny)).mem x y)) ∧
      Dj_principal_d κ lam A G T F p ∧ Rd_entry_d κ lam p ∧
      (∀ x y : ((rt_model_l Y ny)).Domain, Rd_entry_d x y Full ↔ ((rt_model_l Y ny)).mem x A ∧ ((rt_model_l Y ny)).MemberSubset x κ ∧ Rd_entry_d x y p) ∧
      ((rt_model_l Y ny)).IsCofinalSubset H lam ∧ (∀ η : ((rt_model_l Y ny)).Domain, ((rt_model_l Y ny)).mem η H ↔
        ((rt_model_l Y ny)).mem η lam ∧ (η = κ ∨ ((rt_model_l Y ny)).mem κ η) ∧
        ¬ ∃ ξ : ((rt_model_l Y ny)).Domain, ((rt_model_l Y ny)).mem ξ η ∧ ∃ f : ((rt_model_l Y ny)).Domain, ((rt_model_l Y ny)).mem f G ∧ Dj_realize_d F f ξ η) ∧
      ((rt_model_l Y ny)).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZN)) h T B ∧
      (∀ x a : ((rt_model_l Y ny)).Domain, Rd_entry_d x a h ↔ ∃ t, ((rt_model_l Y ny)).mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t a V) ∧
      (∀ x y a b : ((rt_model_l Y ny)).Domain, Rd_entry_d x a h → Rd_entry_d y b h → (((rt_model_l Y ny)).mem x y ↔ ((rt_model_l Y ny)).mem a b)) ∧
      It_comp_d p h j ∧
      (∀ ξ : ((rt_model_l Y ny)).Domain, ((rt_model_l Y ny)).mem ξ lam → Rd_entry_d ξ ξ h) ∧ Rd_entry_d lam lam h ∧
      (∀ ξ : ((rt_model_l Y ny)).Domain, ((rt_model_l Y ny)).mem ξ κ → Rd_entry_d ξ ξ p) ∧
      (∀ x y : ((rt_model_l Y ny)).Domain, Rd_entry_d x y h → ((rt_model_l Y ny)).MemberSubset y lam → x = y) := by
  obtain_dep ⟨j,jmap,jRows⟩ := stacking_kunen_stack_map_l Z nx ny (ZF.modelsKP ZX) (ZF.modelsKP ZN) (ZF.separates_l ZN) hw
    trX trY src dst map κA shift above image trA fixed small
  have localRows (x y : ((rt_model_l Y ny)).Domain) : Rd_entry_d x y Full ↔ ((rt_model_l Y ny)).mem x A ∧ ((rt_model_l Y ny)).MemberSubset x κ ∧
      ∃ z : ((rt_model_l Y ny)).Domain, Rd_entry_d x z j ∧ ∀ t, ((rt_model_l Y ny)).mem t y ↔ ((rt_model_l Y ny)).mem t z ∧ ((rt_model_l Y ny)).mem t lam :=
    (certRows x y).trans (and_congr_right fun xA => and_congr_right fun _ => exists_congr fun z =>
      and_congr_left fun _ => ⟨fun h => (jRows x z).mpr ⟨xA,h⟩, fun h => ((jRows x z).mp h).2⟩)
  obtain_dep ⟨G,D,V,R₀,T,F,p,H,pool,prod,fn,evalRows,edges,col,real,eval,principal,moved,trace,cofinal,gen⟩ :=
    stacking_full_support_generators_from_restriction_l ZN jmap oa lev wn κlim wlam above limit strong localRows
  obtain_dep ⟨h,inj,factor,member⟩ := stacking_full_support_factor_l ZN jmap fn real col evalRows edges eval
  have tr := ja_value_trans_l (ZF.models_kpi_l ZN) lev
  have fixedJ (ξ : ((rt_model_l Y ny)).Domain) (ξκ : ((rt_model_l Y ny)).mem ξ κ) : Rd_entry_d ξ ξ j :=
    (jRows ξ ξ).mpr ⟨tr κ κA ξ ξκ, fixed ξ.val ξκ⟩
  obtain_dep ⟨composition, fixedFactor, fixedLength, fixedPrincipal, fixedSubsets⟩ :=
    stacking_full_support_factor_coordinates_l ZN jmap limit.1 above tr pool fn col eval evalRows
      principal moved fixedJ inj.1 factor
  exact ⟨j,G,D,V,R₀,T,F,p,H,h,jRows,pool,prod,fn,evalRows,edges,col,real,eval,principal,moved,trace,
    cofinal,gen,inj,factor,member,composition,fixedFactor,fixedLength,fixedPrincipal,fixedSubsets⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
