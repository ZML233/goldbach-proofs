import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment

/-! # 等高分支中原逆坍塌的全长扩张子

取原逆坍塌在同一被测域上的限制。每个被测子集的像包含于临界像 `γ`，
所以原图在该域上的限制就是截到 `γ` 的完整算子。折叠栈高度处的局部
算子作为这张完整图的片段被读回。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 从产生局部算子的同一原逆坍塌取得 γ 长的认证图。原图的受测域和
    每条未截的像都保持，因而也能认证高于折叠栈高度的截点。 -/
theoremₛ stacking_regular_full_collapse_cert_l
    {ω θ P T k κ γ lam Stack E targetStack targetE p t R S F D U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k) (κγ : Rd_entry_d κ γ k)
    (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ k)
    (stackEdge : Rd_entry_d Stack targetStack k) (eEdge : Rd_entry_d E targetE k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam) :
    ∃ G V, M.IsPowerSetOf V γ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G D V ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G k D ∧ Je_fragment_d lam G F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ Stack E G ∧
      ∀ x z, Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a γ := by
  let kp := ZF.modelsKP (ZFC.models_zf_l C)
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  obtain_dep ⟨_, regular, countable, binary, moved, localEdge, _⟩ := cert
  have cardγ := regular.isCardinal
  have wP := trP κ (map.1.1.input_mem_of_pairMember κγ) ω wκ
  have above := cardγ.1.transitive κ moved ω wκ
  have stackP : M.MemberSubset Stack P := trP Stack (map.1.1.input_mem_of_pairMember stackEdge)
  have domainP : M.MemberSubset D P := fun x xD => stackP x ((domain x).mp xD).1
  have imageSubset {x y} (xκ : M.MemberSubset x κ) (xy : Rd_entry_d x y k) :
      M.MemberSubset y γ := (map.subset_l (ZFC.models_zf_l C) hw trP trT src dst xy κγ).mp xκ
  obtainₛ G, restriction := ⟪k ↾ D⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ V, pow := ⟪𝒫(γ)⟫
  have fn : Fn0_d D V G := (fn0_of_function_l kp
    (restriction.isSetFunctionFromTo map.1.1 domainP)).retarget_l (by
      intro x z xz
      obtain ⟨xD, xzk⟩ := (restriction.2 x z).mp xz
      exact (pow z).mpr (imageSubset ((domain x).mp xD).2 xzk))
  have rawRows x z : Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧ Rd_entry_d x z k :=
    (restriction.2 x z).trans ((and_congr (domain x) Iff.rfl).trans and_assoc)
  have fragment : Je_fragment_d lam G F := by
    apply Je_fragment_d.of_entries_l (ZFC.models_zf_l C).1 (fun q hq => graph.1.1 q hq)
    intro x z
    refine (rows x z).trans ⟨?_, ?_⟩
    · rintro ⟨xStack, xκ, y, xy, cut⟩
      exact ⟨y, (rawRows x y).mpr ⟨xStack, xκ, xy⟩, ra_cut_iff_l.mpr cut⟩
    · rintro ⟨y, xy, cut⟩
      obtain ⟨xStack, xκ, xyk⟩ := (rawRows x y).mp xy
      exact ⟨xStack, xκ, y, xyk, ra_cut_iff_l.mp cut⟩
  have actualRows x z : Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a γ := by
    refine (rawRows x z).trans (and_congr_right fun _ => and_congr_right fun xκ => ?_)
    constructor
    · intro xz
      exact ⟨z, xz, fun a => ⟨fun az => ⟨az, imageSubset xκ xz a az⟩, And.left⟩⟩
    · rintro ⟨y, xy, cut⟩
      have eq := (ZFC.models_zf_l C).1.eq_of_same_members y z fun a =>
        ⟨fun ay => (cut a).mpr ⟨ay, imageSubset xκ xy a ay⟩, fun az => ((cut a).mp az).1⟩
      exact eq ▸ xy
  have wθ := lim.1.transitive γ γθ ω above
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ :=
    ⟨cardγ, ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (cardγ.1.transitive ω above)⟩
  obtain_dep ⟨χ, H, χθ, χT, HT, next, hH⟩ :=
    stacking_kunen_hereditary_target_power_l C hw inf lim hT largeTarget
  have γχ := (next.2 γ cardγ.1).mpr (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h))
  have wχ := next.1.transitive γ γχ ω above
  have regχ := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw inf next
  obtain_dep ⟨_, A, trA, _, AH⟩ := stacking_kunen_hereditary_preimage_l (ZFC.models_zf_l C) hw lim wθ hT trP
    src dst map κγ γθ χθ χT HT next hH
  obtain_dep ⟨a, b, R₀, S₀, j, left, right, hj, edge, read, keep, closedA⟩ :=
    stacking_kunen_restrict_to_hereditary_l C wf hw wP trP trT trA src dst map AH κγ
      regχ wχ γχ hH closed
  obtain_dep ⟨Q, trQ, eQ, qγ⟩ := smallE
  have eH := (hH targetE).mpr (ZF.hmem_of_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) trQ eQ γχ qγ)
  have eA := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst eEdge AH).mpr eH
  have jFixed ξ (hξ : M.mem ξ κ) : Rd_entry_d ξ ξ j := by
    have ξχ := next.1.transitive γ γχ ξ (cardγ.1.transitive κ moved ξ hξ)
    exact (read ξ ξ).mpr ⟨fixed ξ hξ, ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regχ.isLimitOrdinal hH ξχ⟩
  have domA x (xStack : M.mem x Stack) (xκ : M.MemberSubset x κ) : M.mem x A := by
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (stackP x xStack)
    exact hj.1.1.input_mem_of_pairMember (keep x y xκ xy)
  have critical : Rd_entry_d κ γ G :=
    (restriction.2 κ γ).mpr ⟨graph.input_mem_of_pairMember localEdge, κγ⟩
  refine ⟨G, V, pow, fn0_function_l kp fn, restriction, fragment, ?_, actualRows⟩
  refine ⟨Or.inl rfl, regular, countable, binary, moved, critical, χ, A, H, a, b, R₀, S₀, j,
    next, hH, trA, eA, edge, jFixed, left, right, hj, closedA, domA, ?_⟩
  intro x z
  exact (actualRows x z).trans (and_congr_right fun _ => and_congr_right fun xκ =>
    exists_congr fun y => and_congr_left fun _ =>
      ⟨fun xy => keep x y xκ xy, fun xy => ((read x y).mp xy).1⟩)

end YesMetaZFC.SetTheory.InnerModel.Stacking
