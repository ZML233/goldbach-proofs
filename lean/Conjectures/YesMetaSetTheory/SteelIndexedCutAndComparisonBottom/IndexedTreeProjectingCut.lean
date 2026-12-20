import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.IndexedTreeCut
import Conjectures.YesMetaSetTheory.SteelProjectingCut.ProjectingCut

/-! # 原树长度给出第一度投影候选的底部

从原树各完成扩张子长度在候选载体中的覆盖得到截点以下的序数。
用已有的遗漏集构造最早投影层，并刻画其底部的序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 第一投影候选的底部恰好包含原树各索引长度以下的序数。 -/
theoremₛ steel_projection_cut_of_indexed_omission_l (Z : M.Models ZF)
    {ω c₀ β T Q G E S P A α Y B c R ξ W i₀ lam₀ : M.Domain}
    (tree : It_tree_core_d Z ω c₀ β T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E S P) (length : M.IsLimitOrdinal β)
    (cofinal : ∀ i, M.mem i β → ∃ j lam, (i = j ∨ M.mem i j) ∧
      Steel_indexed_application_d ω Q E S P j lam)
    (increasing : ∀ i j l m, M.mem i j → Steel_indexed_application_d ω Q E S P i l →
      Steel_indexed_application_d ω Q E S P j m → M.mem l m)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (cover : ∀ i lam, Steel_indexed_application_d ω Q E S P i lam → M.MemberSubset lam Y)
    (trace : Ra_cut_d A Y B) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y B R)
    (used : Steel_indexed_application_d ω Q E S P i₀ lam₀)
    (below : M.mem ξ lam₀) (absent : ¬ M.mem W Y)
    (defined : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c Y ξ W)
    (sound : ∀ r p, Ra_p1_d (ZF.modelsKP Z) ω c Y r p → ∃ T b L,
      (∀ x, M.mem x T ↔ M.mem x r ∨ x = p) ∧ M.IsOrdinal b ∧ Ra_order_value_d B b Y L ∧
      Ra_sw_hull_d (ZF.modelsKP Z) ω B Y L T Y) :
    ∃ δ a U P' c' R' ρ p b V B' D,
      Steel_indexed_cut_d ω Q E S P δ ∧ (a = α ∨ M.mem a α) ∧ (U = Y ∨ M.mem U Y) ∧
      Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P' c' R' ρ p ∧
      Ja_value_d A b V ∧ Ra_height_d δ V ∧ (b = a ∨ M.mem b a) ∧
      Ra_cut_d A V B' ∧ Ra_cut_d P' V B' ∧
      M.MemberSubset D ρ ∧ M.MemberSubset D δ ∧ ¬ M.mem D U ∧ ¬ M.mem D V ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω c' U ρ p D ∧
      ∀ x, M.IsOrdinal x → (M.mem x V ↔
        ∃ i lam, Steel_indexed_application_d ω Q E S P i lam ∧ M.mem x lam) := by
  obtain_dep ⟨_, _, _, δ, _, _, _, _, _, _, cut, _⟩ :=
    tree.indexed_cut_l Z moves length cofinal increasing
  have lt := (cut.read ξ).mpr ⟨i₀, lam₀, used, below⟩
  have sub : M.MemberSubset δ Y := by
    intro x hx
    obtain_dep ⟨i, lam, row, xl⟩ := (cut.read x).mp hx
    exact cover i lam row x xl
  obtain_dep ⟨a, U, P', c', R', ρ, p, b, V, B', D, bound, initial, first, bottom, height,
    ba, cutA, cutP, smallρ, smallδ, noU, noV, code⟩ :=
    steel_projection_cut_of_omission_l Z tree.omega cut.limit oa level sub trace src lt absent defined sound
  exact ⟨δ, a, U, P', c', R', ρ, p, b, V, B', D, cut, bound, initial, first, bottom, height,
    ba, cutA, cutP, smallρ, smallδ, noU, noV, code,
    fun x ox => (and_iff_left ox).symm.trans ((height x).symm.trans (cut.read x))⟩

end YesMetaZFC.SetTheory.InnerModel
