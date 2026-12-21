import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderSeedBound
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.TopExtenderShortFactor

/-! # 同一短超幂的临界点像

在原短商中读取每个有限支撑代表。在原移位临界点像以下，短求值图
的值域恰为切点。短长两个实际坍塌及它们的公共求值因子全部保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_short_cut_range_l
    {ω A α X P Y Q j κ k ξ K R G J O H D p T V q c C W : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d A α X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (cut : Je_cutpoint_d X κ k j ξ) (κξ : M.mem κ ξ) (limξ : M.IsLimitOrdinal ξ)
    (family : Em_source_d ω κ ξ X G) (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J O H D p T V)
    (limit : Di_limit_d D p T V q C W) (length : Ep_length_d Z ω κ ξ X R j Y q c C W) :
    ∀ z, M.mem z k →
      ((∃ E u, M.mem E C ∧ Rd_entry_d u E q ∧ Ee_node_d j u z) ↔ M.mem z ξ) := by
  intro z zk
  constructor
  · rintro ⟨E, u, _, uE, a, B, f, pair, fB, value⟩
    have rep : Ep_repr_d q a f E := ⟨u, B, pair, fB, uE⟩
    obtain_dep ⟨fX, n, hn, ha, S, space, fn⟩ := rep.source_l Z family system limit
    exact sharp4MOmega_cut_seed_value_l Z oa source src ty emb crit cut κξ limξ
      hn ha space fX fn value zk
  · intro zξ
    obtain_dep ⟨_, _, _, _, _, e, _, _, _, _, _, _, _, range, _, _, fixed, _, _, _⟩ := length
    exact (range z).mp ⟨z, (fixed z zξ : Rd_entry_d z z e)⟩

/-- 原有限支撑系统和公共求值因子在切点处的实际像。 -/
noncomputable def Momega_top_isc_factor_d
    (ω X Y R j κ k ξ G q c C W : M.Domain) : Prop :=
    M.IsLimitOrdinal ξ ∧
    ∃ J₀ O₀ H₀ D₀ p₀ T₀ V₀ q₀ c₀ U₀ W₀,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J₀ O₀ H₀ D₀ p₀ T₀ V₀ ∧ Di_limit_d D₀ p₀ T₀ V₀ q₀ U₀ W₀ ∧
      Wf_rel_d U₀ W₀ ∧ Ep_length_d Z ω κ ξ X R j Y q₀ c₀ U₀ W₀ ∧
      ∃ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ κ₁ g₀ g₁ e,
        Ep_realizer_d Z ω X q₀ b₀ c₀ U₀ W₀ d₀ N₀ i₀ ∧ Ep_realizer_d Z ω X q b₁ c C W d₁ N₁ i₁ ∧
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₀ κ ξ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₁ κ κ₁ ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₀ N₀ Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ N₁ Y ∧
        (∀ y, (∃ x, Rd_entry_d x y g₀) ↔ ∃ E u, M.mem E U₀ ∧ Rd_entry_d u E q₀ ∧ Ee_node_d j u y) ∧
        (∀ y, (∃ x, Rd_entry_d x y g₁) ↔ ∃ E u, M.mem E C ∧ Rd_entry_d u E q ∧ Ee_node_d j u y) ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁ ∧
        (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z g₀ ∧ Rd_entry_d y z g₁) ∧
        (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z e ↔ Rd_entry_d x z i₁)) ∧
        (∀ x, M.mem x ξ → Rd_entry_d x x e) ∧ Rd_entry_d ξ κ₁ e ∧ M.mem ξ κ₁ ∧
        (∀ y, M.mem y k → ((∃ x, Rd_entry_d x y g₀) ↔ M.mem y ξ))

/-- 短超幂把原 κ 送到切点 ξ，原公共求值因子再把 ξ 送到原长超幂的临界点像。 -/
theoremₛ Momega_top_short_factor_d.critical_cut_l
    {ω A α X P Y Q j κ k ξ K R L F G q c C W : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d A α X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (cut : Je_cutpoint_d X κ k j ξ) (κξ : M.mem κ ξ)
    (family : Em_source_d ω κ L X F) (sub : M.MemberSubset ξ L)
    (rows : Momega_support_cut_d ω ξ F G)
    (factor : Momega_top_short_factor_d Z ω X Y R j κ k ξ G q c C W) :
    Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c C W := by
  obtain_dep ⟨limξ, J₀, O₀, H₀, D₀, p₀, T₀, V₀, q₀, c₀, U₀, W₀, system, limit, wf, length,
    b₀, d₀, N₀, i₀, κ₀, b₁, d₁, N₁, i₁, κ₁, g₀, g₁, e, real₀, real₁, crit₀, crit₁,
    inj₀, inj₁, range₀, range₁, inj, read, mem, commute, fixed, edge, ξκ₁, critical⟩ := factor
  have shortFamily := rows.source_family_l Z family sub
  have range := momega_short_cut_range_l Z oa source src ty emb crit cut κξ limξ shortFamily system limit length
  have same : κ₀ = ξ := critical.mpr (fun y yk hy => (range y yk).mp hy)
  exact ⟨limξ, J₀, O₀, H₀, D₀, p₀, T₀, V₀, q₀, c₀, U₀, W₀, system, limit, wf, length,
    b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁, κ₁, g₀, g₁, e, real₀, real₁, same ▸ crit₀, crit₁,
    inj₀, inj₁, range₀, range₁, inj, read, mem, commute, fixed, same ▸ edge, ξκ₁,
    fun y yk => (range₀ y).trans (range y yk)⟩

end YesMetaZFC.SetTheory.InnerModel

