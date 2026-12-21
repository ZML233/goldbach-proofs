import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertifiedCutpointRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # Stacking Lemma 5.1 真截点处的被动初段

Jensen 索引使用序数高度。被动截取仅留下索引严格小于该高度的行。
认证中的幂集基数界把短支撑的内部后继推到长支撑以下，因而可以
在原栈像与认证核心模型的共同扩张子序列中构造整个被动初段。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Je_seq_index_below_d / je_seq_index_below_m (p η) in M :=
  ⟪∃ i ∈ η, ∃ x y, Rd_triple_d(p, i, x, y)⟫

/-- 扩张子三元组以 Jensen 索引为首坐标。 -/
def Je_seq_indexed_d (E : M.Domain) : Prop :=
  ∀ p, M.mem p E → ∃ i x y, M.IsOrdinal i ∧ Rd_triple_d p i x y

/-- 实际被动序列截取，其中不含索引等于 η 的行。 -/
def Je_seq_passive_cut_d (E η P : M.Domain) : Prop :=
  ∀ p, M.mem p P ↔ M.mem p E ∧ Je_seq_index_below_d p η

private theoremₛ je_seq_index_mem_l {V p η i x y : M.Domain}
    (tr : M.TransitiveSet V) (height : Ra_height_d η V) (hp : M.mem p V)
    (oi : M.IsOrdinal i) (code : Rd_triple_d p i x y) : M.mem i η := by
  obtain_dep ⟨q, _, pair⟩ := code
  exact (height i).mpr ⟨(pair.mem_l M tr hp).1, oi⟩

variable (Z : M.Models ZF)

/-- Claim 3 的二元幂集界给出 α 与 λ 之间的环境基数。
    π(S) 中每个严格介于 α 与内部后继 η 之间的序数都可在 π(S) 内单射到 α，
    故环境基数夹住了这个内部后继。 -/
theoremₛ stacking_cutpoint_successor_below_length_l
    {ω κ lam α A E H η : M.Domain}
    (cert : Stacking_collapse_cert_d Z ω κ lam α A E H)
    (cut : M.mem α lam) (oη : M.IsOrdinal η)
    (below : ∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α) :
    M.mem η lam := by
  have binary := cert.2.2.2.1
  obtain_dep ⟨P, δ, pow, card, αδ⟩ := binary.2 α cut
  have δlam := binary.1 α P δ cut pow card
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη card.1.1 with eq | ηδ | δη
  · exact eq.symm ▸ δlam
  · exact cert.2.1.isCardinal.1.transitive δ δlam η ηδ
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 αδ (below δ αδ δη)).elim

include Z in
/-- 若扩张子序列在 λ 以下逐行一致，则高度 η ≤ λ 的相同被动层
    同时由两张实际截取序列生成，且两边的谓词迹是同一个集合。 -/
theoremₛ stacking_shared_passive_prefix_l {E₀ E₁ a V η lam : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E₀ a V) (height : Ra_height_d η V)
    (sub : M.MemberSubset η lam)
    (indexed₀ : Je_seq_indexed_d E₀) (indexed₁ : Je_seq_indexed_d E₁)
    (agree : ∀ i x y p, M.mem i lam → Rd_triple_d p i x y → (M.mem p E₀ ↔ M.mem p E₁)) :
    ∃ P B, Je_seq_passive_cut_d E₀ η P ∧ Je_seq_passive_cut_d E₁ η P ∧
      Ra_cut_d P V B ∧ Ra_cut_d E₀ V B ∧ Ra_cut_d E₁ V B ∧
      Ja_value_d P a V ∧ Ja_value_d E₁ a V := by
  let k := ZF.modelsKP Z
  obtainₛ P, read := ⟪p ∈ E₀ | Je_seq_index_below_d(p, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have cut₀ : Je_seq_passive_cut_d E₀ η P := read
  have cut₁ : Je_seq_passive_cut_d E₁ η P := by
    intro p
    exact (cut₀ p).trans (and_congr_left fun h => by
      obtain_dep ⟨i, iη, x, y, code⟩ := h
      exact agree i x y p (sub i iη) code)
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have localMark {P₀ : M.Domain} (idx : Je_seq_indexed_d P₀)
      (pcut : Je_seq_passive_cut_d P₀ η P) :
      ∀ p, M.mem p V → (M.mem p P ↔ M.mem p P₀) := by
    intro p hp
    refine ⟨fun h => ((pcut p).mp h).1, ?_⟩
    intro h
    obtain_dep ⟨i, x, y, oi, code⟩ := idx p h
    exact (pcut p).mpr ⟨h, i, je_seq_index_mem_l tr height hp oi code, x, y, code⟩
  have eq₀ := localMark indexed₀ cut₀
  have eq₁ := localMark indexed₁ cut₁
  obtain_dep ⟨B, trace⟩ := ra_cut_exists_l k P V
  have trace₀ : Ra_cut_d E₀ V B := ra_cut_iff_l.mpr fun p =>
    ((ra_cut_iff_l.mp trace) p).trans (and_congr_right fun hp => eq₀ p hp)
  have trace₁ : Ra_cut_d E₁ V B := ra_cut_iff_l.mpr fun p =>
    ((ra_cut_iff_l.mp trace) p).trans (and_congr_right fun hp => eq₁ p hp)
  exact ⟨P, B, cut₀, cut₁, trace, trace₀, trace₁,
    ja_value_congr_l (ZF.models_kpi_l Z) oa lev (fun p hp => (eq₀ p hp).symm),
    ja_value_congr_l (ZF.models_kpi_l Z) oa lev (fun p hp => (eq₀ p hp).symm.trans (eq₁ p hp))⟩

/-- Lemma 5.1 Case 1 的目标使用同一载体、同一被动序列和同一谓词迹。
    η 是 π(S) 计算的 α 的后继基数所对应的序数高度，a 是该层的宏索引。 -/
theoremₛ stacking_certified_cutpoint_passive_prefix_l
    {ω κ lam α A E H E₀ E₁ a V η : M.Domain}
    (cert : Stacking_collapse_cert_d Z ω κ lam α A E H)
    (cut : M.mem α lam) (oη : M.IsOrdinal η)
    (below : ∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E₀ a V) (height : Ra_height_d η V)
    (indexed₀ : Je_seq_indexed_d E₀) (indexed₁ : Je_seq_indexed_d E₁)
    (agree : ∀ i x y p, M.mem i lam → Rd_triple_d p i x y → (M.mem p E₀ ↔ M.mem p E₁)) :
    M.mem η lam ∧ ∃ P B, Je_seq_passive_cut_d E₀ η P ∧ Je_seq_passive_cut_d E₁ η P ∧
      Ra_cut_d P V B ∧ Ra_cut_d E₀ V B ∧ Ra_cut_d E₁ V B ∧
      Ja_value_d P a V ∧ Ja_value_d E₁ a V := by
  have bound := stacking_cutpoint_successor_below_length_l Z cert cut oη below
  exact ⟨bound, stacking_shared_passive_prefix_l Z oa lev height
    (cert.2.1.isCardinal.1.transitive η bound) indexed₀ indexed₁ agree⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
