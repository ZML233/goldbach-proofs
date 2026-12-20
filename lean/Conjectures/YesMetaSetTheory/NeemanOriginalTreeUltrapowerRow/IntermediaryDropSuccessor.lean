import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryDropMaps
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySourceTable
import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediarySuccessor

/-! # 严格见证下降时的实际中介后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Neeman 引理 4.2.9 的严格下降分支。用原树的换源集合选出坍塌壳，
    由共同秩层推出扩张子施加条件，再在同一个中介超幂上实现图 15 的两条箭头。 -/
theoremₛ it_intermediary_drop_successor_l
    {ω κ₀ κ₁ κ₂ K₀ K₁ K₂ L₀ L₁ L₂ F₀ F₁ F₂ X₀ X₁ X₂ R₀ R₁ R₂ c₀ c₁ c₂
      N₀ N₁ N₂ S₀ S₁ S₂ b₀ b₁ b₂ πζ kζ τζ π₀₂ σ₀₁ σ₁₂ σ₀₂
      J₀ O₀ Z₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ e₀ P₀ U₀ m₀ g₀ i₀ j₀
      J₂ O₂ Z₂ A₂ p₂ T₂ V₂ q₂ C₂ W₂ e₂ P₂ m₂ g₂ i₂ j₂ k₀₂
      hCode Hζ δ₀ δ₁ Vlo Vhi Kowner len T Q G E Θ Nrows Krows s n pred edge θpred θs u : M.Domain}
    (source₀ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ K₀ X₀ R₀) (source₁ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ K₁ X₁ R₁)
    (source₂ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₂ K₂ X₂ R₂)
    (model₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (model₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁) (model₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₂ X₂ R₂)
    (predMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ hCode X₀ Hζ πζ)
    (uncollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ hCode X₁ Hζ kζ)
    (upperMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω hCode c₂ Hζ X₂ τζ)
    (range : ∀ x y, Rd_entry_d x y πζ → ∃ v, Rd_entry_d v y kζ)
    (vlo : M.mem Vlo X₀) (rankLo : Vr_d X₀ δ₀ Vlo) (limLo : M.IsLimitOrdinal δ₀)
    (critLo : M.mem κ₀ Vlo)
    (vhi : M.mem Vhi X₁) (rankHi : Vr_d X₁ δ₁ Vhi) (limHi : M.IsLimitOrdinal δ₁)
    (critHi : M.mem κ₁ Vhi)
    (fixedLo : ∀ x y, M.mem x Vlo → Rd_entry_d x y πζ → Rd_entry_d y y kζ)
    (agreeLo : ∀ x y, M.mem x Vlo → Rd_entry_d x y πζ → Rd_entry_d x y σ₀₁)
    (fixedHi : ∀ x, M.mem x Vhi → Rd_entry_d x x kζ)
    (agreeHi : ∀ x y, M.mem x Vhi → Rd_entry_d x y τζ → Rd_entry_d x y σ₁₂)
    (pCrit₀ : Rd_entry_d κ₀ κ₁ πζ) (pCrit₁ : Rd_entry_d κ₁ κ₂ τζ)
    (composePred : It_comp_d πζ τζ π₀₂)
    (own₀ : M.TransitiveSet N₀) (own₁ : M.TransitiveSet N₁) (own₂ : M.TransitiveSet N₂)
    (hon₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ N₀ S₀) (hon₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ N₁ S₁) (hon₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₂ N₂ S₂)
    (sig₀₁ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₁ N₀ N₁ σ₀₁) (sig₁₂ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ N₁ N₂ σ₁₂)
    (theory₀ : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N₀ S₀) (theory₁ : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N₁ S₁)
    (omega₀ : M.mem ω N₀) (omega₁ : M.mem ω N₁)
    (l₀₁ : Rd_entry_d L₀ L₁ σ₀₁) (l₁₂ : Rd_entry_d L₁ L₂ σ₁₂)
    (f₀₁ : Rd_entry_d F₀ F₁ σ₀₁) (f₁₂ : Rd_entry_d F₁ F₂ σ₁₂)
    (composeSig : It_comp_d σ₀₁ σ₁₂ σ₀₂)
    (family₀ : Em_source_d ω κ₀ L₀ X₀ F₀) (coherent₀ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₀ L₀ X₀ F₀)
    (ownerFamily : Em_source_d ω κ₁ L₁ N₁ F₁) (ownerCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ N₁ F₁)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ Kowner N₁ S₁)
    (vOwner : M.mem Vhi N₁) (rankOwner : Vr_d N₁ δ₁ Vhi)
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
      Ep_value_d q₀ g₀ a f x → Ep_value_d q₂ g₂ a' f' y → Rd_entry_d x y k₀₂)
    (witness : It_drop_witness_d Z ω len Q G E Θ)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q G)
    (fullRows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Nrows) (hullRows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Krows)
    (rows : ∀ i j, M.mem j len → It_pred_d T i j →
      (∃ c, Rd_entry_d i c Nrows) ∧ (∃ c, Rd_entry_d i c Krows))
    (successor : M.SuccessorOf s n) (predEdge : It_pred_d T pred s) (mapEdge : It_map_d G pred s edge)
    (before : Rd_entry_d pred θpred Θ) (after : Rd_entry_d s θs Θ) (image : Rd_entry_d θpred u edge)
    (drop : M.mem θs u) (hullRow : Rd_entry_d pred c₁ Krows) :
    ∃ Switch Nodes Apply, (∀ j, M.mem j Switch ↔ It_witness_switch_d T G Θ j) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Apply ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Nodes Apply ∧
      M.mem s Switch ∧ Rd_entry_d s c₁ Apply ∧
      ∃ φ ψ, It_comp_d φ kζ πζ ∧ It_comp_d kζ τζ ψ ∧ It_comp_d φ ψ π₀₂ ∧
      ∃ J₁ O₁ Z₁ A₁ p₁ T₁ V₁ q₁ C₁ W₁ e₁ P₁ U₁ m₁ g₁ j₁ k₀₁ k₁₂,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ X₁ R₁ F₁ J₁ O₁ Z₁ A₁ p₁ T₁ V₁ ∧
      Di_limit_d A₁ p₁ T₁ V₁ q₁ C₁ W₁ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₁ C₁ W₁ ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) m₁ P₁ U₁ ∧ M.TransitiveSet P₁ ∧ Wc_graph_d C₁ W₁ g₁ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ C₁ P₁ ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ₁ L₁ F₁ c₁ m₁ j₁ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₀ m₁ P₀ P₁ k₀₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω m₁ m₂ P₁ P₂ k₁₂ ∧
      It_comp_d k₀₁ k₁₂ k₀₂ ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ₀₁ → Rd_entry_d f f' φ →
        Ep_value_d q₀ g₀ a f x → Ep_value_d q₁ g₁ a' f' y → Rd_entry_d x y k₀₁) ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ₁₂ → Rd_entry_d f f' ψ →
        Ep_value_d q₁ g₁ a f x → Ep_value_d q₂ g₂ a' f' y → Rd_entry_d x y k₁₂) ∧
      (∀ x x' y y', Rd_entry_d x x' φ → Rd_entry_d x y j₀ → Rd_entry_d x' y' j₁ →
        Rd_entry_d y y' k₀₁) ∧
      ∀ x x' y y', Rd_entry_d x x' ψ → Rd_entry_d x y j₁ → Rd_entry_d x' y' j₂ →
        Rd_entry_d y y' k₁₂ := by
  obtain ⟨Switch, Nodes, Apply, readSwitch, _, sourceFn, sourceDomain, readSource⟩ :=
    witness.intermediary_sources_l Z diagram fullRows hullRows rows
  have switched := (readSwitch s).mpr
    ⟨n, pred, edge, θpred, θs, u, successor, predEdge, mapEdge, before, after, image, drop⟩
  have selected := (readSource s n pred edge θpred θs u c₁
    successor predEdge mapEdge before after image).mpr (Or.inl ⟨drop, hullRow⟩)
  obtain ⟨φ, ψ, hφ, hψ, lower, upper, composePi, κφ, κψ, tests₀, tests₁⟩ :=
    it_intermediary_drop_maps_l Z source₀ source₁ predMap uncollapse upperMap range
      vlo rankLo limLo critLo vhi rankHi limHi critHi fixedLo agreeLo fixedHi agreeHi
      pCrit₀ pCrit₁ composePred
  have agree : Ea_agree_d ω κ₁ N₁ X₁ := fun l D A hl space sub =>
    ((ownerSource.rank_agree_l Z vOwner rankOwner limHi critHi l D A hl space sub).symm).trans
      (source₁.rank_agree_l Z vhi rankHi limHi critHi l D A hl space sub)
  have middle := it_intermediary_successor_l Z source₀ source₁ source₂ model₀ model₁ model₂
    hφ hψ κφ κψ own₀ own₁ own₂ hon₀ hon₁ hon₂ sig₀₁ sig₁₂ theory₀ theory₁ omega₀ omega₁
    l₀₁ l₁₂ f₀₁ f₁₂ tests₀ tests₁ composePi composeSig family₀ coherent₀ ownerFamily ownerCoherent agree
    family₂ coherent₂ system₀ limit₀ quot₀ end₀ collapse₀ bij₀ constants₀ comp₀
    system₂ limit₂ quot₂ collapse₂ forward₂ constants₂ comp₂ direct directValue
  exact ⟨Switch, Nodes, Apply, readSwitch, sourceFn, sourceDomain, switched, selected,
    φ, ψ, lower, upper, composePi, middle⟩

end YesMetaZFC.SetTheory.LargeCardinal
