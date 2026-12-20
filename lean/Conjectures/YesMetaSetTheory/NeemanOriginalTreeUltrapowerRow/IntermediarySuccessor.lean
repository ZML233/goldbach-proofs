import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryMiddleUltrapower
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryCopyTriangle

/-! # Neeman 图 15 的中介后继

用两条原源箭头搬运代表，用两条所属箭头搬运支撑。整个复合使用
同一次构造得到的中介后继。给定的首尾超幂及原直达复制图直接参与计算。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Starting with the original and copied ultrapowers, build the middle ultrapower
    and prove that the two actual lifted copy maps compose to the given direct one.
    The representative maps are `πζ, τζ` in the equality case and
    `kζ⁻¹ ∘ πζ, τζ ∘ kζ` on the smaller source in the strict case. -/
theoremₛ it_intermediary_successor_l
    {ω κ₀ κ₁ κ₂ K₀ K₁ K₂ L₀ L₁ L₂ F₀ F₁ F₂ X₀ X₁ X₂ R₀ R₁ R₂ c₀ c₁ c₂
      N₀ N₁ N₂ S₀ S₁ S₂ b₀ b₁ b₂ π₀₁ π₁₂ π₀₂ σ₀₁ σ₁₂ σ₀₂
      J₀ O₀ Z₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ e₀ P₀ U₀ m₀ g₀ i₀ j₀
      J₂ O₂ Z₂ A₂ p₂ T₂ V₂ q₂ C₂ W₂ e₂ P₂ m₂ g₂ i₂ j₂ k₀₂ : M.Domain}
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
    (composePi : It_comp_d π₀₁ π₁₂ π₀₂) (composeSig : It_comp_d σ₀₁ σ₁₂ σ₀₂)
    (family₀ : Em_source_d ω κ₀ L₀ X₀ F₀) (coherent₀ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ X₀ F₀)
    (ownerFamily : Em_source_d ω κ₁ L₁ N₁ F₁) (ownerCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ N₁ F₁)
    (agree : Ea_agree_d ω κ₁ N₁ X₁)
    (family₂ : Em_source_d ω κ₂ L₂ X₂ F₂) (coherent₂ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ X₂ F₂)
    (system₀ : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ X₀ R₀ F₀ J₀ O₀ Z₀ A₀ p₀ T₀ V₀)
    (limit₀ : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀) (quot₀ : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ W₀)
    (end₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) m₀ P₀ U₀)
    (collapse₀ : Wc_graph_d C₀ W₀ g₀) (bij₀ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₀ C₀ P₀)
    (constants₀ : Ep_constants_d X₀ q₀ i₀) (comp₀ : It_comp_d i₀ g₀ j₀)
    (system₂ : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ L₂ X₂ R₂ F₂ J₂ O₂ Z₂ A₂ p₂ T₂ V₂)
    (limit₂ : Di_limit_d A₂ p₂ T₂ V₂ q₂ C₂ W₂) (quot₂ : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₂ C₂ W₂)
    (collapse₂ : Wc_graph_d C₂ W₂ g₂) (forward₂ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e₂ m₂ C₂ P₂ g₂)
    (constants₂ : Ep_constants_d X₂ q₂ i₂) (comp₂ : It_comp_d i₂ g₂ j₂)
    (direct : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₀ m₂ P₀ P₂ k₀₂)
    (directValue : ∀ a a' f f' x y, Rd_entry_d a a' σ₀₂ → Rd_entry_d f f' π₀₂ →
      Ep_value_d q₀ g₀ a f x → Ep_value_d q₂ g₂ a' f' y → Rd_entry_d x y k₀₂) :
    ∃ J₁ O₁ Z₁ A₁ p₁ T₁ V₁ q₁ C₁ W₁ e₁ P₁ U₁ m₁ g₁ j₁ k₀₁ k₁₂,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ X₁ R₁ F₁ J₁ O₁ Z₁ A₁ p₁ T₁ V₁ ∧
      Di_limit_d A₁ p₁ T₁ V₁ q₁ C₁ W₁ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₁ C₁ W₁ ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) m₁ P₁ U₁ ∧ M.TransitiveSet P₁ ∧ Wc_graph_d C₁ W₁ g₁ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ C₁ P₁ ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ F₁ c₁ m₁ j₁ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₀ m₁ P₀ P₁ k₀₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₁ m₂ P₁ P₂ k₁₂ ∧
      It_comp_d k₀₁ k₁₂ k₀₂ ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ₀₁ → Rd_entry_d f f' π₀₁ →
        Ep_value_d q₀ g₀ a f x → Ep_value_d q₁ g₁ a' f' y → Rd_entry_d x y k₀₁) ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ₁₂ → Rd_entry_d f f' π₁₂ →
        Ep_value_d q₁ g₁ a f x → Ep_value_d q₂ g₂ a' f' y → Rd_entry_d x y k₁₂) ∧
      (∀ x x' y y', Rd_entry_d x x' π₀₁ → Rd_entry_d x y j₀ → Rd_entry_d x' y' j₁ →
        Rd_entry_d y y' k₀₁) ∧
      ∀ x x' y y', Rd_entry_d x x' π₁₂ → Rd_entry_d x y j₁ → Rd_entry_d x' y' j₂ →
        Rd_entry_d y y' k₁₂ := by
  obtain ⟨J₁, O₁, Z₁, A₁, p₁, T₁, V₁, q₁, C₁, W₁, e₁, P₁, U₁, m₁, g₁, i₁, j₁, k₁₂,
    system₁, limit₁, quot₁, end₁, trans₁, collapse₁, bij₁, forward₁, _, constants₁, comp₁,
    ultra₁, right, rightValue, rightSquare⟩ :=
    it_intermediary_middle_ultrapower_l Z source₁ source₂ model₁ model₂ pi₁₂ pCrit₁
      own₁ own₂ hon₁ hon₂ sig₁₂ theory₁ omega₁ l₁₂ f₁₂ ownerFamily ownerCoherent agree maps₁
      family₂ coherent₂ system₂ limit₂ quot₂ collapse₂ forward₂ constants₂ comp₂
  have family₁ := ownerFamily.transfer_l agree
  have coherent₁ := ownerCoherent.transfer_l Z agree
  obtain ⟨raw, _, _, elementary, _, _, readRaw, _, _, _⟩ :=
    ep_copy_l Z source₀ source₁ model₀ model₁ pi₀₁ pCrit₀ own₀ own₁ hon₀ hon₁ sig₀₁
      theory₀ omega₀ l₀₁ f₀₁ family₀ family₁ coherent₀ coherent₁ maps₀
      system₀ limit₀ quot₀ system₁ limit₁ quot₁
  obtain ⟨k₀₁, left, leftValue, leftSquare⟩ :=
    ep_intermediary_copy_collapse_l Z source₀ source₁ model₀ model₁ pi₀₁ pCrit₀
      own₀ own₁ hon₀ hon₁ sig₀₁ omega₀ l₀₁ f₀₁ family₀ family₁
      system₀ limit₀ system₁ limit₁ quot₀ end₀ collapse₀ bij₀ forward₁
      elementary readRaw constants₀ comp₀ constants₁ comp₁
  have lift₀ a f x (value : Ep_value_d q₀ g₀ a f x) : ∃ a' f' y,
      Rd_entry_d a a' σ₀₁ ∧ Rd_entry_d f f' π₀₁ ∧ Ep_value_d q₁ g₁ a' f' y := by
    obtain ⟨E, rep, _⟩ := value
    obtain ⟨hf, n, hn, ha, D, space, ff⟩ := rep.source_l Z family₀ system₀ limit₀
    have support := (system₀.indices a).mp (rep.index_l Z system₀ limit₀)
    exact ep_intermediary_value_image_l Z source₀ source₁ model₀ model₁ pi₀₁ pCrit₀
      own₀ own₁ hon₀ hon₁ sig₀₁ omega₀ l₀₁ f₀₁ family₀ family₁ system₁ limit₁
      (fn0_of_function_l (ZF.modelsKP Z) bij₁.1.1) hn support ha space hf ff
  have lift₁ a f x (value : Ep_value_d q₁ g₁ a f x) : ∃ a' f' y,
      Rd_entry_d a a' σ₁₂ ∧ Rd_entry_d f f' π₁₂ ∧ Ep_value_d q₂ g₂ a' f' y := by
    obtain ⟨E, rep, _⟩ := value
    obtain ⟨hf, n, hn, ha, D, space, ff⟩ := rep.source_l Z family₁ system₁ limit₁
    have support := (system₁.indices a).mp (rep.index_l Z system₁ limit₁)
    exact ep_intermediary_value_image_l Z source₁ source₂ model₁ model₂ pi₁₂ pCrit₁
      own₁ own₂ hon₁ hon₂ sig₁₂ omega₁ l₁₂ f₁₂ family₁ family₂ system₂ limit₂
      (fn0_of_function_l (ZF.modelsKP Z) forward₂.1.1) hn support ha space hf ff
  have composition := ep_intermediary_copy_triangle_l Z family₀ system₀ limit₀ bij₀ left right direct
    composePi composeSig lift₀ lift₁ leftValue rightValue directValue
  exact ⟨J₁, O₁, Z₁, A₁, p₁, T₁, V₁, q₁, C₁, W₁, e₁, P₁, U₁, m₁, g₁, j₁, k₀₁, k₁₂,
    system₁, limit₁, quot₁, end₁, trans₁, collapse₁, bij₁, ultra₁, left, right,
    composition, leftValue, rightValue, leftSquare, rightSquare⟩

end YesMetaZFC.SetTheory.LargeCardinal
