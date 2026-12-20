import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySuccessor

/-! # 从实际超幂入边构造中介复制

原端和目标端的商、归并与常值嵌入均从入边的超幂证书读出。代表图和支撑图
逐边复合后仍满足有限幂检验，因此可构造直达标准复制，再与中介两腿识别。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ it_intermediary_comp_tests_l
    {ω κ κ' K K' X R Y S a b π τ πτ p q pq : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (middle : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y π) (crit : Rd_entry_d κ κ' π)
    (low : Ea_maps_d ω κ X π p) (high : Ea_maps_d ω κ' Y τ q)
    (reps : It_comp_d π τ πτ) (supports : It_comp_d p q pq) :
    Ea_maps_d ω κ X πτ pq := by
  intro n D A C hn space hA subset AC
  obtain_dep ⟨B, AB, BC⟩ := (reps.2 A C).mp AC
  obtain_dep ⟨D', _, DD⟩ := left.1.1.2.2 D (source.space_mem_l Z hn space)
  have space' := ep_space_map_l Z source middle mx my left crit hn space DD
  have sub' := (left.subset_l Z source.omega source.transitive middle.transitive mx my AB DD).mp subset
  exact (supports.2 A C).mpr ⟨B, low n D A B hn space hA subset AB,
    high n D' B C hn space' (left.1.1.output_mem_of_pairMember AB) sub' BC⟩

/-- 实际出入边给出两条标准复制及直达标准复制，无需给出原商数据或另给直达复制代表式。 -/
theoremₛ it_intermediary_persistent_copy_l
    {ω κ₀ κ₁ κ₂ K₀ K₁ K₂ L₀ L₁ L₂ F₀ F₁ F₂ X₀ X₁ X₂ R₀ R₁ R₂ c₀ c₁ c₂
      N₀ N₁ N₂ S₀ S₁ S₂ b₀ b₁ b₂ π₀₁ π₁₂ σ₀₁ σ₁₂ P₀ U₀ m₀ j₀ P₂ U₂ m₂ j₂ : M.Domain}
    (source₀ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ K₀ X₀ R₀) (source₁ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ K₁ X₁ R₁)
    (source₂ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ K₂ X₂ R₂)
    (model₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (model₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁) (model₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₂ X₂ R₂)
    (pi₀₁ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c₁ X₀ X₁ π₀₁) (pi₁₂ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ c₂ X₁ X₂ π₁₂)
    (pCrit₀ : Rd_entry_d κ₀ κ₁ π₀₁) (pCrit₁ : Rd_entry_d κ₁ κ₂ π₁₂)
    (own₀ : M.TransitiveSet N₀) (own₁ : M.TransitiveSet N₁) (own₂ : M.TransitiveSet N₂)
    (hon₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ N₀ S₀) (hon₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ N₁ S₁) (hon₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₂ N₂ S₂)
    (sig₀₁ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₁ N₀ N₁ σ₀₁) (sig₁₂ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ N₁ N₂ σ₁₂)
    (theory₀ : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N₀ S₀) (theory₁ : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N₁ S₁)
    (omega₀ : M.mem ω N₀) (omega₁ : M.mem ω N₁)
    (l₀₁ : Rd_entry_d L₀ L₁ σ₀₁) (l₁₂ : Rd_entry_d L₁ L₂ σ₁₂)
    (f₀₁ : Rd_entry_d F₀ F₁ σ₀₁) (f₁₂ : Rd_entry_d F₁ F₂ σ₁₂)
    (maps₀ : Ea_maps_d ω κ₀ X₀ π₀₁ σ₀₁) (maps₁ : Ea_maps_d ω κ₁ X₁ π₁₂ σ₁₂)
    (family₀ : Em_source_d ω κ₀ L₀ X₀ F₀) (coherent₀ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ X₀ F₀)
    (ownerFamily : Em_source_d ω κ₁ L₁ N₁ F₁) (ownerCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ N₁ F₁)
    (agree : Ea_agree_d ω κ₁ N₁ X₁)
    (family₂ : Em_source_d ω κ₂ L₂ X₂ F₂) (coherent₂ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ X₂ F₂)
    (end₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) m₀ P₀ U₀) (end₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) m₂ P₂ U₂)
    (original : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ F₀ c₀ m₀ j₀)
    (copied : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ F₂ c₂ m₂ j₂) :
    ∃ P₁ U₁ m₁ j₁ k₀₁ k₁₂ k₀₂,
      Smem_d (kp_pair_l (ZF.modelsKP Z)) m₁ P₁ U₁ ∧ M.TransitiveSet P₁ ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ F₁ c₁ m₁ j₁ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₀ m₁ P₀ P₁ k₀₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₁ m₂ P₁ P₂ k₁₂ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₀ m₂ P₀ P₂ k₀₂ ∧
      It_comp_d k₀₁ k₁₂ k₀₂ ∧
      (∀ x x' y y', Rd_entry_d x x' π₀₁ → Rd_entry_d x y j₀ → Rd_entry_d x' y' j₁ →
        Rd_entry_d y y' k₀₁) ∧
      (∀ x x' y y', Rd_entry_d x x' π₁₂ → Rd_entry_d x y j₁ → Rd_entry_d x' y' j₂ →
        Rd_entry_d y y' k₁₂) := by
  obtain_dep ⟨X₀', R₀', P₀', U₀', J₀, O₀, Z₀, A₀, p₀, T₀, V₀, q₀, e₀, C₀, W₀, i₀, g₀,
    md₀, ed₀, sys₀, lim₀, quot₀, wc₀, bij₀, _, _, const₀, _, cmp₀⟩ := original
  obtain_dep ⟨eX₀, eR₀⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md₀.1 model₀.1
  obtain_dep ⟨eP₀, eU₀⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ed₀.1 end₀.1
  subst X₀' R₀' P₀' U₀'
  obtain_dep ⟨X₂', R₂', P₂', U₂', J₂, O₂, Z₂, A₂, p₂, T₂, V₂, q₂, e₂, C₂, W₂, i₂, g₂,
    md₂, ed₂, sys₂, lim₂, quot₂, wc₂, _, for₂, _, const₂, _, cmp₂⟩ := copied
  obtain_dep ⟨eX₂, eR₂⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md₂.1 model₂.1
  obtain_dep ⟨eP₂, eU₂⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ed₂.1 end₂.1
  subst X₂' R₂' P₂' U₂'
  obtain_dep ⟨π₀₂, pi₀₂, composePi⟩ := it_comp_elementary_l Z pi₀₁ pi₁₂
  obtain_dep ⟨σ₀₂, sig₀₂, composeSig⟩ := it_comp_elementary_l Z sig₀₁ sig₁₂
  have pCrit₂ := (composePi.2 κ₀ κ₂).mpr ⟨κ₁, pCrit₀, pCrit₁⟩
  have l₀₂ := (composeSig.2 L₀ L₂).mpr ⟨L₁, l₀₁, l₁₂⟩
  have f₀₂ := (composeSig.2 F₀ F₂).mpr ⟨F₁, f₀₁, f₁₂⟩
  have maps₂ := it_intermediary_comp_tests_l Z source₀ source₁ model₀ model₁ pi₀₁ pCrit₀
    maps₀ maps₁ composePi composeSig
  obtain_dep ⟨_, _, _, raw, _, _, read, _, _, _⟩ :=
    ep_copy_l Z source₀ source₂ model₀ model₂ pi₀₂ pCrit₂ own₀ own₂ hon₀ hon₂ sig₀₂
      theory₀ omega₀ l₀₂ f₀₂ family₀ family₂ coherent₀ coherent₂ maps₂ sys₀ lim₀ quot₀ sys₂ lim₂ quot₂
  obtain_dep ⟨k₀₂, direct, directValue, _⟩ :=
    ep_intermediary_copy_collapse_l Z source₀ source₂ model₀ model₂ pi₀₂ pCrit₂
      own₀ own₂ hon₀ hon₂ sig₀₂ omega₀ l₀₂ f₀₂ family₀ family₂
      sys₀ lim₀ sys₂ lim₂ quot₀ end₀ wc₀ bij₀ for₂ raw read const₀ cmp₀ const₂ cmp₂
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, P₁, U₁, m₁, _, j₁, k₀₁, k₁₂,
    _, _, _, end₁, trans₁, _, _, ultra, left, right, triangle, _, _, leftSquare, rightSquare⟩ :=
    it_intermediary_successor_l Z source₀ source₁ source₂ model₀ model₁ model₂ pi₀₁ pi₁₂ pCrit₀ pCrit₁
      own₀ own₁ own₂ hon₀ hon₁ hon₂ sig₀₁ sig₁₂ theory₀ theory₁ omega₀ omega₁
      l₀₁ l₁₂ f₀₁ f₁₂ maps₀ maps₁ composePi composeSig
      family₀ coherent₀ ownerFamily ownerCoherent agree family₂ coherent₂ sys₀ lim₀ quot₀ end₀
      wc₀ bij₀ const₀ cmp₀ sys₂ lim₂ quot₂ wc₂ for₂ const₂ cmp₂ direct directValue
  exact ⟨P₁, U₁, m₁, j₁, k₀₁, k₁₂, k₀₂, end₁, trans₁, ultra,
    left, right, direct, triangle, leftSquare, rightSquare⟩

end YesMetaZFC.SetTheory.LargeCardinal
