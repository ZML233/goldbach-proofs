import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyBounded
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 既定后继超幂之间的复制图

固定两侧的原商、坍塌和常值嵌入。复制支撑和代表后，先在原商中
读回节点等式，再沿两侧坍塌得到实际的初等图及常值交换图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在既定的目标超幂中，搬运后的支撑和代表都可求值。 -/
theoremₛ ep_intermediary_value_image_l
    {ω κ κ' K K' L L' X R Y S c d π O R₀ O' S₀ b b' σ F
      J' O₁ Z' A' p' T' V' q' C' W' F' P' g' n a D f}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (hκ : Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet O) (owner' : M.TransitiveSet O')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' S₀) (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (hωO : M.mem ω O) (hL : Rd_entry_d L L' σ) (hF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ' L' Y F')
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y S F' J' O₁ Z' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W') (collapse' : Fn0_d C' P' g')
    (hnum : M.mem n ω) (support : Ei_d ω L a) (ha : Fn0_d n L a)
    (space : Ep_space_d κ n D) (hf : M.mem f X) (ff : Fn0_d D X f) :
    ∃ a' f' y, Rd_entry_d a a' σ ∧ Rd_entry_d f f' π ∧ Ep_value_d q' g' a' f' y := by
  obtain ⟨U, aU⟩ := family.total n a hnum ha
  have aO := (rd_entry_transitive_l owner (hσ.1.1.input_mem_of_pairMember hF) aU).1
  obtain ⟨a', _, aa⟩ := hσ.1.1.2.2 a aO
  obtain ⟨f', hf', ff'⟩ := hπ.1.1.2.2 f hf
  have targetSupport := (system'.indices a').mpr
    (ec_support_image_l Z source.omega owner owner' h₀ h₁ hσ hωO hL aa support)
  have targetFn := (hσ.function_l Z source.omega owner owner' h₀ h₁
    (hσ.natural_l Z source.omega owner owner' h₀ h₁ hωO n hnum) hL aa).mp ha
  obtain ⟨D', _, dD⟩ := hπ.1.1.2.2 D (source.space_mem_l Z hnum space)
  have targetSpace := ep_space_map_l Z source target hm hn hπ hκ hnum space dD
  have targetRep := (hπ.sfun_l Z source.omega source.transitive target.transitive hm hn dD ff'
    (source.function_l Z hf ff)).function_l target.transitive
  obtain ⟨E', hE', rep⟩ := ep_repr_exists_l Z family' system' limit' targetSupport targetFn targetSpace hf' targetRep
  obtain ⟨y, _, yEdge⟩ := collapse'.2.1 E' hE'
  exact ⟨a', f', y, aa, ff', E', rep, yEdge⟩

/-- The two squares use the same actual copy graph. One reads arbitrary
    finite-support values and the other fixes the pre-existing constant arrows. -/
theoremₛ ep_intermediary_copy_collapse_l
    {ω κ κ' K K' L L' X R Y S c d π O R₀ O' S₀ b b' σ F F'
      J O₀ Z₀ A p T V q C W J' O₁ Z' A' p' T' V' q' C' W'
      e e' P RP P' m m' g g' i i' j j' τ}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (hκ : Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet O) (owner' : M.TransitiveSet O')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' S₀) (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (hωO : M.mem ω O) (hL : Rd_entry_d L L' σ) (hF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ' L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O₀ Z₀ A p T V) (limit : Di_limit_d A p T V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y S F' J' O₁ Z' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W')
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W) (pModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) m P RP)
    (wc : Wc_graph_d C W g) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C P)
    (forward' : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e' m' C' P' g')
    (hτ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' C C' τ)
    (copy : ∀ E H, Rd_entry_d E H τ ↔
      M.mem E C ∧ ∃ u, Rd_entry_d u E q ∧ Ec_node_d π σ q' u H)
    (constants : Ep_constants_d X q i) (comp : It_comp_d i g j)
    (constants' : Ep_constants_d Y q' i') (comp' : It_comp_d i' g' j') :
    ∃ k, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m m' P P' k ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ → Rd_entry_d f f' π →
        Ep_value_d q g a f x → Ep_value_d q' g' a' f' y → Rd_entry_d x y k) ∧
      ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j → Rd_entry_d x' y' j' →
        Rd_entry_d y y' k := by
  obtainₛ inverse, invBij, invRead := ⟪invₛ(g)⟫ using (kp_pair_l (ZF.modelsKP Z)) via bij
  have raw := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  have back := smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega pModel.1 model invBij (by
    intro x y E H xE yH
    have Ex := (invRead x E).mp xE
    have Hy := (invRead y H).mp yH
    have mem := wc.member_l raw bij.1.2 Ex Hy
    exact (pModel.2 x y).trans
      ((and_iff_right (bij.1.1.output_mem_of_pairMember Ex)).trans
        ((and_iff_right (bij.1.1.output_mem_of_pairMember Hy)).trans mem.symm)))
  obtain ⟨t, ht, specT⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z back hτ
  obtain ⟨k, hk, specK⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z ht forward'
  have arrows {E H x y} (Ex : Rd_entry_d E x g) (Hy : Rd_entry_d H y g')
      (EH : Rd_entry_d E H τ) : Rd_entry_d x y k := by
    have hx := bij.1.1.output_mem_of_pairMember Ex
    have xH := (specT x H).mpr ⟨hx, E, (invRead x E).mpr Ex, EH⟩
    exact (specK x y).mpr ⟨hx, H, xH, Hy⟩
  refine ⟨k, hk, ?_, ?_⟩
  · rintro a a' f f' x y aa ff ⟨E, rE, Ex⟩ ⟨H, rH, Hy⟩
    exact arrows Ex Hy (ep_copy_repr_l limit.projection copy aa ff rE rH)
  · intro x x' y y' xx xy x'y'
    obtain ⟨E, xE, Ey⟩ := (comp.2 x y).mp xy
    obtain ⟨H, x'H, Hy'⟩ := (comp'.2 x' y').mp x'y'
    obtain ⟨u, a, B, f, D, _, fn, const, member, tag, proj⟩ := constants x E xE
    obtain ⟨u', a', B', f', D', _, fn', const', member', tag', proj'⟩ := constants' x' H x'H
    exact arrows Ey Hy' (ep_copy_constant_l Z source target hm hn hπ hκ owner owner' h₀ h₁ hσ hωO hL hF
      family family' system limit system' limit' copy xx (fn.function_l source.transitive)
      const ⟨u, B, tag, member, proj⟩ (fn'.function_l target.transitive) const' ⟨u', B', tag', member', proj'⟩)

end YesMetaZFC.SetTheory.LargeCardinal
