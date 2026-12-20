import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportPrincipalTrace

/-! # 全长因子与常值嵌入的交换三角

同一个代表同时读出常值嵌入和限制图的值。坍塌固定 λ 内的坐标，
并保留落在 λ 的幂集中的求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ stacking_full_support_factor_coordinates_l {κ lam A B j G D V R T F p h : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (olam : M.IsOrdinal lam) (κlam : M.mem κ lam) (tr : M.TransitiveSet A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (read : ∀ a b x y, Rd_entry_d a x V → Rd_entry_d b y V → (Rd_entry_d a b R ↔ M.mem x y))
    (eval : ∀ t z, Rd_entry_d t z V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M t f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ z g)
    (principal : Dj_principal_d κ lam A G T F p)
    (moved : Rd_entry_d κ lam p) (sourceFixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ j)
    (factor : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B)
    (rows : ∀ x y, Rd_entry_d x y h ↔ ∃ t, M.mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t y V) :
    It_comp_d p h j ∧
      (∀ ξ, M.mem ξ lam → Rd_entry_d ξ ξ h) ∧ Rd_entry_d lam lam h ∧
      (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ p) ∧
      ∀ x y, Rd_entry_d x y h → M.MemberSubset y lam → x = y := by
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have cover := stacking_full_evaluation_covers_length_l Z map pool (tr κ κA) eval
  have fixed := stacking_full_support_collapse_subsets_l Z olam fn collapse read cover
  have fixedImage x y (xy : Rd_entry_d x y h) (sub : M.MemberSubset y lam) : x = y := by
    obtain_dep ⟨t, _, tx, ty⟩ := (rows x y).mp xy
    exact fixed t y x ty tx sub
  have commute {x y z} (xy : Rd_entry_d x y p) (xz : Rd_entry_d x z j) : Rd_entry_d y z h := by
    obtain_dep ⟨t, ty, tz⟩ := stacking_full_support_principal_eval_l Z map pool principal eval xy xz
    exact (rows y z).mpr ⟨t, (fn.bound_l tz).1, ty, tz⟩
  have composition : It_comp_d p h j := by
    refine ⟨?_, fun x z => ⟨?_, ?_⟩⟩
    · intro t tj
      obtain_dep ⟨x, _, z, _, tag⟩ := (fn0_of_function_l (ZF.modelsKP Z) map.inject.1).1 t tj
      exact ⟨x, z, tag⟩
    · intro xz
      obtain_dep ⟨y, _, xy⟩ := principal.1.2.1 x (map.inject.1.input_mem_of_pairMember xz)
      exact ⟨y, xy, commute xy xz⟩
    · rintro ⟨y, xy, yz⟩
      have xA := ((principal.2 x y).mp xy).1
      obtain_dep ⟨w, _, xw⟩ := map.inject.1.2.2 x xA
      have eq := factor.1.2 y w z (commute xy xw) yz
      exact eq ▸ xw
  refine ⟨composition, ?_, commute moved map.move, ?_, fixedImage⟩
  · intro ξ ξlam
    obtain_dep ⟨t, tξ⟩ := cover ξ ξlam
    have tD := (fn.bound_l tξ).1
    obtain_dep ⟨y, _, ty⟩ := collapse.function.2.1 t tD
    have eq := fixed t ξ y tξ ty (olam.transitive ξ ξlam)
    exact (rows ξ ξ).mpr ⟨t, tD, eq ▸ ty, tξ⟩
  · intro ξ ξκ
    obtain_dep ⟨y, ξy, yξ⟩ := (composition.2 ξ ξ).mp (sourceFixed ξ ξκ)
    have ξlam := olam.transitive κ κlam ξ ξκ
    exact fixedImage y ξ yξ (olam.transitive ξ ξlam) ▸ ξy

end YesMetaZFC.SetTheory.InnerModel.Stacking
