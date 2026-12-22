import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.HereditaryRestriction
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.HereditaryPowerBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # Stacking mice，正则弱覆盖所用的局部坍塌认证

定义 2.2 的二元幂集上确界允许较小序数的幂集基数达到认证基数。定理 3.4
在可数闭壳的逆坍塌上使用这个界。这里从原逆坍塌构造到后继遗传层的限制，
并以同一张图构造截到原栈高度的幂集算子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用内部基数比较表达 `2^{<γ} = γ`：所有较小二元幂至多为 γ，
    且每个较小序数都严格低于其中某个二元幂。 -/
noncomputable def Stacking_binary_power_sup_d (γ : M.Domain) : Prop :=
  (∀ α P δ, M.mem α γ → M.IsPowerSetOf P α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P →
    δ = γ ∨ M.mem δ γ) ∧
  (∀ β, M.mem β γ → ∃ P δ, M.IsPowerSetOf P β ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P ∧ M.mem β δ)

/-- 由实际幂集单射验证定义 2.2 的上确界条件。下界来自原幂集的 Cantor 定理。 -/
theoremₛ stacking_binary_power_sup_of_bound_l {γ : M.Domain}
    (cardγ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) γ)
    (powers : ∀ α P, M.mem α γ → M.IsPowerSetOf P α → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P γ) :
    Stacking_binary_power_sup_d Z γ := by
  let kp := ZF.modelsKP Z
  constructor
  · intro α P δ αγ pow card
    obtain_dep ⟨f, ff⟩ := card.2
    obtain_dep ⟨g, gg⟩ := powers α P αγ pow
    rcases KP.ordinal_trichotomy_l kp card.1.1 cardγ.1 with eq | δγ | γδ
    · exact Or.inl eq
    · exact Or.inr δγ
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 γδ
        (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) ff.1 gg)).elim
  · intro β βγ
    obtainₛ P, pow := ⟪𝒫(β)⟫
    obtain_dep ⟨δ, f, card, ff⟩ := ZF.bounded_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z cardγ.1 (powers β P βγ pow)
    have eq : M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) δ P := ⟨f, ff⟩
    have cantor := ZF.cardinalLess_powerSet Z (kp_pair_l (ZF.modelsKP Z)) pow
    have no : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P β := fun back =>
      cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z (kp_pair_l (ZF.modelsKP Z)) cantor.1 back)
    obtain_dep ⟨g, gg⟩ := eq.symm Z (kp_pair_l (ZF.modelsKP Z))
    refine ⟨P, δ, pow, ⟨card, eq⟩, ?_⟩
    rcases KP.ordinal_trichotomy_l kp (cardγ.1.mem βγ) card.1 with same | βδ | δβ
    · exact (no ⟨g, same.symm ▸ gg.1⟩).elim
    · exact βδ
    · obtainₛ h, hh := ⟪δ ↪ β⟫ using (kp_pair_l (ZF.modelsKP Z)) via ((cardγ.1.mem βγ).transitive δ δβ)
      exact (no (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) gg.1 hh)).elim

/-- 定义 2.2 的认证图。`E` 是原预鼠扩张子序列在临界点处的限制，`F` 是
    栈载体上原 κ 子集的幂集算子，且其 κ 行恰好是认证长度。 -/
noncomputable def Stacking_collapse_cert_2_2_d (ω κ γ cutoff Stack E F : M.Domain) : Prop :=
  (cutoff = γ ∨ M.mem cutoff γ) ∧ M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) γ ∧
  (∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) W ω η →
    ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) W μ) ∧
  Stacking_binary_power_sup_d Z γ ∧ M.mem κ γ ∧ Rd_entry_d κ cutoff F ∧
  ∃ χ A H a b R S j, M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP Z)) χ H ∧ M.TransitiveSet A ∧
    M.mem E A ∧ Rd_entry_d κ γ j ∧
    (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ j) ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a A R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b H S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A H j ∧
    (∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω A → M.mem f A) ∧
    (∀ x, M.mem x Stack → M.MemberSubset x κ → M.mem x A) ∧
    ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t cutoff

variable (C : M.Models ZFC)

/-- 定理 3.4 的壳坍塌给出长度恰为折叠栈序数高度的算子。由栈的大小界
    证明该高度低于 γ，再从 `Hθ` 中回读真正的 `H_{γ⁺}` 及其传递原像。
    每条算子行都用原逆坍塌得到，并在限制至后继遗传层后保持。 -/
theoremₛ stacking_regular_local_collapse_cert_l
    {ω θ P T k κ γ lam Stack E E' p t R S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wP : M.mem ω P)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k) (κγ : Rd_entry_d κ γ k)
    (moved : M.mem κ γ) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ k)
    (above : M.mem ω γ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (stackP : M.MemberSubset Stack P) (κStack : M.mem κ Stack)
    (olam : M.IsOrdinal lam) (height : Ra_height_d lam Stack)
    (smallStack : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Stack μ)
    (eEdge : Rd_entry_d E E' k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem E' Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ) :
    M.mem lam γ ∧ ∃ F D U, Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  let kp := ZF.modelsKP (ZFC.models_zf_l C)
  have cardγ := regular.isCardinal
  have lamγ : M.mem lam γ := by
    obtain_dep ⟨μ, μγ, f, ff⟩ := smallStack
    have sub : M.MemberSubset lam Stack := fun x hx => ((height x).mp hx).1
    obtainₛ g, gg := ⟪lam ↪ Stack⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via sub
    have bound := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) gg ff
    have no := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) cardγ μγ
    rcases KP.ordinal_trichotomy_l kp olam cardγ.1 with same | below | aboveLam
    · exact (no (same ▸ bound)).elim
    · exact below
    · obtainₛ h, hh := ⟪γ ↪ lam⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via (olam.transitive γ aboveLam)
      obtain_dep ⟨i, ii⟩ := bound
      exact (no (ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hh ii)).elim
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
    stacking_kunen_restrict_to_hereditary_l C wf hw wP trP (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT)
      trA src dst map AH κγ regχ wχ γχ hH closed
  obtain_dep ⟨Q, trQ, eQ, qγ⟩ := smallE
  have eH := (hH E').mpr (ZF.hmem_of_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) trQ eQ γχ qγ)
  have eA := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst eEdge AH).mpr eH
  have jFixed ξ (hξ : M.mem ξ κ) : Rd_entry_d ξ ξ j := by
    have ξχ := next.1.transitive γ γχ ξ (cardγ.1.transitive κ moved ξ hξ)
    exact (read ξ ξ).mpr ⟨fixed ξ hξ, ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regχ.isLimitOrdinal hH ξχ⟩
  have domA x (xS : M.mem x Stack) (sub : M.MemberSubset x κ) : M.mem x A := by
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (stackP x xS)
    exact hj.1.1.input_mem_of_pairMember (keep x y sub xy)
  let fn := fn0_of_function_l kp map.1.1
  obtainₛ D, dom := ⟪x ∈ Stack | x ⊆ κ⟫
  obtainₛ U, pow := ⟪𝒫(lam)⟫
  obtainₛ F, graph, rows := ⟪x ∈ D ↦ z ∈ U | ∃ y ∈ T, Rd_entry_d(x, y, k) ∧
    ∀ s, s ∈ z ↔ s ∈ y ∧ s ∈ lam⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case total =>
    intro x xD
    obtain_dep ⟨y, yT, xy⟩ := fn.2.1 x (stackP x ((dom x).mp xD).1)
    obtain_dep ⟨z, cut⟩ := KP.intersection_exists_d kp y lam
    exact ⟨z, y, yT, xy, cut⟩
  case unique =>
    intro x xD z v hz hv
    obtain_dep ⟨y, yT, xy, yz⟩ := hz
    obtain_dep ⟨w, wT, xw, wv⟩ := hv
    have eq := fn.2.2 x (stackP x ((dom x).mp xD).1) y yT w wT xy xw
    subst w
    exact (ZFC.models_zf_l C).1.eq_of_same_members z v fun s => (yz s).trans (wv s).symm
  case bound =>
    intro x z _ hz
    obtain_dep ⟨_, _, _, cut⟩ := hz
    exact (pow z).mpr (fun s hs => ((cut s).mp hs).2)
  have originalRows (x z : M.Domain) : Rd_entry_d x z F ↔
      M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam := by
    refine (rows x z).trans ⟨?_, ?_⟩
    · rintro ⟨xD, y, _, xy, cut⟩
      obtain ⟨xS, xκ⟩ := (dom x).mp xD
      exact ⟨xS, xκ, y, xy, cut⟩
    · rintro ⟨xS, xκ, y, xy, cut⟩
      exact ⟨(dom x).mpr ⟨xS, xκ⟩, y, (fn.bound_l xy).2, xy, cut⟩
  have criticalRow : Rd_entry_d κ lam F := (originalRows κ lam).mpr ⟨κStack, (fun _ h => h), γ, κγ,
    fun s => ⟨fun hs => ⟨cardγ.1.transitive lam lamγ s hs, hs⟩, And.right⟩⟩
  have cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F := by
    refine ⟨Or.inr lamγ, regular, countable, stacking_binary_power_sup_of_bound_l (ZFC.models_zf_l C) cardγ powers,
      moved, criticalRow, χ, A, H, a, b, R₀, S₀, j, next, hH, trA, eA, edge, jFixed,
      left, right, hj, closedA, domA, ?_⟩
    intro x z
    refine (originalRows x z).trans ⟨?_, ?_⟩
    · rintro ⟨xS, xκ, y, xy, cut⟩
      exact ⟨xS, xκ, y, keep x y xκ xy, cut⟩
    · rintro ⟨xS, xκ, y, xy, cut⟩
      exact ⟨xS, xκ, y, ((read x y).mp xy).1, cut⟩
  exact ⟨lamγ, F, D, U, cert, graph, dom, pow, originalRows⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
