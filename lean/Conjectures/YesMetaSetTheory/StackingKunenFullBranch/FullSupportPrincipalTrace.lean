import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportCollapseCoordinates

/-! # 全长常值图在被测域上的读回

常值代表及其单点值界都属于原栈。被测子集的原像函数求值在 λ 内，
故实际坍塌保留该值，与 Claim 3 的派生算子逐行相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

private theoremₛ stacking_stack_constant_l {κ A G x : M.Domain}
    (cl : Rd_closed_d A) (tr : M.TransitiveSet A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) (xA : M.mem x A) :
    ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
  obtain_dep ⟨U,uA,single⟩ := cl.exists_l (ZF.modelsKP Z) .pair xA xA xA
  have xU : M.mem x U := (single x).mpr (.inl rfl)
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ Formula.extensionalEq (.bound 1) (.bound 2)
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have read i u : φ.denote ρ u i ↔ u = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fA,fn,choose⟩ := pool.select uA φ ρ (fun _ => xA)
    (fun i _ => ⟨x,xU,(read i x).mpr rfl⟩)
  refine ⟨f,(pool.read f).mpr ⟨fn.mono_target_l (tr U uA),fA⟩,fun i ik => ?_⟩
  obtain_dep ⟨v,_,iv⟩ := fn.2.1 i ik
  exact (read i v).mp (choose i v iv) ▸ iv

private theoremₛ stacking_full_constant_image_l {κ lam A B j x z f g : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (xz : Rd_entry_d x z j) (fg : Rd_entry_d f g j) (constant : Rs_const_d κ x f) :
    Rs_const_d lam z g := by
  let φ : Formula 1 3 := Formula.forallMem (.bound 0) (rd_entry0_m .newest (.bound 2) (.bound 3))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Rs_const_d a b c := by
    simp only [φ, Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have transfer := map.delta (φ := φ) (.forallMem _ (rd_entry0_delta_l ..))
    (by simp -implicitDefEqProofs [φ]) (ρ κ x f) (ρ lam z g)
    (Fin.cases (.inl map.move) (Fin.cases (.inl xz) (fun _ => .inl fg)))
  exact (read lam z g).mp (transfer.mp ((read κ x f).mpr constant))

/-- 同一常值代表将主嵌入与原栈限制图的两条边，分别读进坍塌和实际求值。 -/
theoremₛ stacking_full_support_principal_eval_l {κ lam A B j G T F p V x y z : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (main : Dj_principal_d κ lam A G T F p)
    (eval : ∀ t w, Rd_entry_d t w V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M t f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ w g)
    (xy : Rd_entry_d x y p) (xz : Rd_entry_d x z j) :
    ∃ t, Rd_entry_d t y F ∧ Rd_entry_d t z V := by
  obtain_dep ⟨_, f, fG, constant, ξ, ξlam, t, tag, ty⟩ := (main.2 x y).mp xy
  obtain_dep ⟨g, _, fg⟩ := map.inject.1.2.2 f ((pool.read f).mp fG).2
  have value := stacking_full_constant_image_l Z map xz fg constant ξ ξlam
  exact ⟨t, ty, (eval t z).mpr ⟨f, fG, ξ, ξlam, tag, g, fg, value⟩⟩

/-- 对同一张全长坍塌图，常值映射在全部被测子集上逐边等于 Claim 3 的图。 -/
theoremₛ stacking_full_support_principal_trace_l
    {κ lam A B j G D V R T F Full : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j) (olam : M.IsOrdinal lam)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) (tr : M.TransitiveSet A)
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F)
    (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (read : ∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y))
    (eval : ∀ p x, Rd_entry_d p x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M p f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g)
    (rows : ∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ z, Rd_entry_d x z j ∧ ∀ t, M.mem t y ↔ M.mem t z ∧ M.mem t lam) :
    ∃ p, Dj_principal_d κ lam A G T F p ∧ Rd_entry_d κ lam p ∧
      ∀ x y, Rd_entry_d x y Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p := by
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have cover := stacking_full_evaluation_covers_length_l Z map pool (tr κ κA) eval
  have fixed := stacking_full_support_collapse_subsets_l Z olam fn collapse read cover
  obtain_dep ⟨p, main⟩ := real.principal_map_l Z
    (fun x xA => stacking_stack_constant_l Z (x := x) real.closed tr pool xA)
  have image_subset {x z} (xz : Rd_entry_d x z j) (sub : M.MemberSubset x κ) : M.MemberSubset z lam := by
    let φ := Formula.subset (.bound 0 : Term 2) (.bound 1)
    let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have sat a b : Formula.satisfies (ρ a b) φ ↔ M.MemberSubset a b := by
      simp only [φ, Formula.satisfies_subset_iff]
      rfl
    have transfer := map.delta (φ := φ) (show φ.IsDelta0 by unfold φ Formula.subset; exact .atom ..)
      ((Formula.subset_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩) (ρ x κ) (ρ z lam)
      (Fin.cases (.inl xz) (fun _ => .inl map.move))
    exact (sat z lam).mp (transfer.mp ((sat x κ).mpr sub))
  have principal_value {x y z} (xy : Rd_entry_d x y p) (xz : Rd_entry_d x z j)
      (sub : M.MemberSubset x κ) : y = z := by
    obtain_dep ⟨a, ay, az⟩ := stacking_full_support_principal_eval_l Z map pool main eval xy xz
    exact fixed a z y az ay (image_subset xz sub)
  obtain_dep ⟨z,_,κz⟩ := main.1.2.1 κ κA
  have moved : Rd_entry_d κ lam p := principal_value κz map.move (fun _ h => h) ▸ κz
  refine ⟨p,main,moved,fun x y => ⟨?_,?_⟩⟩
  · intro xy
    obtain_dep ⟨xA,xκ,z,xz,clip⟩ := (rows x y).mp xy
    obtain_dep ⟨w,_,xw⟩ := main.1.2.1 x xA
    have yEq : y = z := Z.1.eq_of_same_members y z fun t =>
      (clip t).trans ⟨And.left,fun tz => ⟨tz,image_subset xz xκ t tz⟩⟩
    exact ⟨xA,xκ,(principal_value xw xz xκ).trans yEq.symm ▸ xw⟩
  · rintro ⟨xA,xκ,xy⟩
    obtain_dep ⟨z,_,xz⟩ := map.inject.1.2.2 x xA
    have eq := principal_value xy xz xκ
    exact (rows x y).mpr ⟨xA,xκ,z,xz,fun t => eq.symm ▸
      (show M.mem t z ↔ M.mem t z ∧ M.mem t lam from
        ⟨fun tz => ⟨tz,image_subset xz xκ t tz⟩,And.left⟩)⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
