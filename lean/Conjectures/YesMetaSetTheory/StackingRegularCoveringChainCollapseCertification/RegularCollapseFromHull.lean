import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.ClosedHull
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification

/-! # Stacking 定理 3.4 的可数闭壳

给定原连续链中一个可数闭初等壳及其在 γ 中的截面。该壳的实际逆坍塌
同时给出临界点、折叠栈、源壳闭性及其派生的认证算子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 将 `X ∩ γ = κ` 读成原逆坍塌的临界点等式。折叠栈的大小由同一坍塌
    与壳的注入界给出，所以可在该栈的实际序数高度处构造认证。 -/
theoremₛ stacking_regular_collapse_from_hull_l
    {ω θ T X γ κ targetStack targetE c R d S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d)
    (γX : M.mem γ X) (moved : M.mem κ γ) (wκ : M.mem ω κ)
    (cap : ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X)
    (closedX : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω X → M.mem f X)
    (smallX : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ)
    (stackX : M.mem targetStack X) (trTargetStack : M.TransitiveSet targetStack)
    (γStack : M.mem γ targetStack) (eX : M.mem targetE X)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    ∃ P f k p Rp Stack E lam F D U, M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧ M.mem lam γ ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  let K := ZF.modelsKP (ZFC.models_zf_l C)
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  have ordγ := regular.isCardinal.1
  have ordκ := ordγ.mem moved
  have above := ordγ.transitive κ moved ω wκ
  obtain_dep ⟨P, f, k, p, Rp, trP, collapse, bij, reverse, src, map⟩ :=
    selem_collapse_l (ZFC.models_zf_l C) hw trT dst sub elem
  have range (x : M.Domain) : M.mem x X ↔ ∃ a, Rd_entry_d a x k := by
    constructor
    · intro hx
      obtain_dep ⟨a, _, xa⟩ := collapse.function.2.1 x hx
      exact ⟨a, (reverse x a).mpr xa⟩
    · rintro ⟨a, ax⟩
      exact (collapse.function.bound_l ((reverse x a).mp ax)).1
  obtain_dep ⟨incl, fixed⟩ := mem_embedding_fixed_l (ZFC.models_zf_l C) trP map.1
    (fun _ _ _ _ aa bb => map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa bb) ordκ.transitive
    (fun a ha => (range a).mp ((cap a).mp ha).2)
  obtain_dep ⟨b, bP, γb⟩ := collapse.function.2.1 γ γX
  have eqκ : b = κ := by
    apply (ZFC.models_zf_l C).1.eq_of_same_members b κ
    intro a
    constructor
    · intro ab
      obtain_dep ⟨x, xa⟩ := collapse.onto a (trP b bP a ab)
      have xγ := (collapse.member x γ a b xa γb).mpr ab
      have xκ := (cap x).mpr ⟨xγ, (collapse.function.bound_l xa).1⟩
      have same := map.1.2 a x x ((reverse x a).mpr xa) (fixed x xκ)
      exact same.symm ▸ xκ
    · intro aκ
      exact (collapse.member a γ a b ((reverse a a).mp (fixed a aκ)) γb).mp ((cap a).mp aκ).1
  have κγ : Rd_entry_d κ γ k := (reverse γ κ).mpr (eqκ ▸ γb)
  have closedP (g : M.Domain) (gg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P) : M.mem g P := by
    obtain_dep ⟨j, jj, _, back⟩ := stacking_kunen_pull_sequence_l (ZFC.models_zf_l C) hw trP trT src dst map
      fixed range (ordκ.transitive ω wκ) gg
    exact map.1.1.input_mem_of_pairMember (back (closedX j jj))
  obtain_dep ⟨Stack, sP, rawS⟩ := collapse.function.2.1 targetStack stackX
  obtain_dep ⟨E, _, rawE⟩ := collapse.function.2.1 targetE eX
  have sEdge := (reverse targetStack Stack).mpr rawS
  have eEdge := (reverse targetE E).mpr rawE
  have stackP : M.MemberSubset Stack P := trP Stack sP
  have κStack : M.mem κ Stack := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst κγ sEdge).mpr γStack
  have trStack : M.TransitiveSet Stack := by
    intro a ha b hb
    obtain_dep ⟨a', _, aa⟩ := map.1.1.2.2 a (stackP a ha)
    obtain_dep ⟨b', _, bb⟩ := map.1.1.2.2 b (trP a (stackP a ha) b hb)
    have aS := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa sEdge).mp ha
    have ba := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst bb aa).mp hb
    exact (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst bb sEdge).mpr (trTargetStack a' aS b' ba)
  obtain_dep ⟨lam, olam, height⟩ := KP.ordinal_part_l K trStack
  obtain_dep ⟨μ, μγ, q, qq⟩ := smallX
  obtain_dep ⟨g, gg⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) stackP
  obtain_dep ⟨j, jj⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) gg bij.1
  have smallStack : ∃ ν, M.mem ν γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Stack ν :=
    ⟨μ, μγ, ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) jj qq⟩
  obtain_dep ⟨lamγ, F, D, U, cert, graph, dom, pow, rows⟩ :=
    stacking_regular_local_collapse_cert_l C wf hw (incl ω wκ) lim γθ hT trP src dst map
      κγ moved fixed above regular powers countable largeTarget closedP stackP κStack
      olam height smallStack eEdge smallE
  exact ⟨P, f, k, p, Rp, Stack, E, lam, F, D, U, trP, collapse, src, map, reverse, κγ, fixed,
    sEdge, eEdge, olam, height, lamγ, cert, graph, dom, pow, rows⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
