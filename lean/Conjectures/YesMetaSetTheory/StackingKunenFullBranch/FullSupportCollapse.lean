import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportEvaluation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRead
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 实际求值关系的全长坍塌

在 N 中搬运原栈的矩阵逐行等式，使 G × λ 上的扩张子关系
恰好读出实际求值的隶属关系。沿求值图回拉良基性后构造坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_membership_matrix_image_l
    {κ lam A B j f g f' g' R R' : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (ff' : Rd_entry_d f f' j) (gg' : Rd_entry_d g g' j) (rr' : Rd_entry_d R R' j)
    (source : ∀ i, M.mem i κ → ∀ l, M.mem l κ → ∀ u, M.mem u A → ∀ v, M.mem v A →
      Rd_entry_d i u f → Rd_entry_d l v g → (Rd_entry_d i l R ↔ M.mem u v)) :
    ∀ i, M.mem i lam → ∀ l, M.mem l lam → ∀ u, M.mem u B → ∀ v, M.mem v B →
      Rd_entry_d i u f' → Rd_entry_d l v g' → (Rd_entry_d i l R' ↔ M.mem u v) := by
  let φ : Formula 1 5 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (Formula.forallMem (.bound 3) (Formula.forallMem (.bound 4)
      (.imp (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))
        (rd_entry0_m (.bound 2) .newest (.bound 7)))
        (.iff (rd_entry0_m (.bound 3) (.bound 2) (.bound 8)) (.mem (.bound 1) .newest))))))
  let ρ (a b f g r : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases f (Fin.cases g (fun _ => r)))), fun _ => a⟩
  have read a b f g r : Formula.satisfies (ρ a b f g r) φ ↔
      ∀ i, M.mem i a → ∀ l, M.mem l a → ∀ u, M.mem u b → ∀ v, M.mem v b →
        (Rd_entry_d i u f ∧ Rd_entry_d l v g) → (Rd_entry_d i l r ↔ M.mem u v) := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have transfer := map.delta (φ := φ)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
        (.iff (rd_entry0_delta_l ..) (.mem ..)))))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ A f g R) (ρ lam B f' g' R')
    (Fin.cases (.inl map.move) (Fin.cases (.inr ⟨rfl, rfl⟩) (Fin.cases (.inl ff')
      (Fin.cases (.inl gg') (fun _ => .inl rr')))))
  have target := (read lam B f' g' R').mp (transfer.mp ((read κ A f g R).mpr
    (fun i ik l lk u ua v va h => source i ik l lk u ua v va h.1 h.2)))
  exact fun i ik l lk u ua v va iu lv => target i ik l lk u ua v va ⟨iu, lv⟩

/-- 关系 R 的每条边由同一现存求值图读回，坍塌在 N 中实际存在。 -/
theoremₛ stacking_full_support_collapse_l {κ lam A B j G : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (frame : Dj_frame_d (ZF.modelsKP Z) κ A lam B j)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (matrix : ∀ f g, M.mem f G → M.mem g G → Dj_matrix_in_d κ A (Dj_apply_d f g M.mem)) :
    ∃ D V R T F, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D G lam ∧ Fn0_d D B V ∧
      (∀ p x, Rd_entry_d p x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M p f ξ ∧
        ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g) ∧
      (∀ p q, Rd_entry_d p q R ↔ M.mem p D ∧ M.mem q D ∧ Dj_ext_edge_d κ j p q) ∧
      (∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y)) ∧
      Wc_map_d D R T F := by
  obtain_dep ⟨D, V, prod, fnV, eval⟩ := stacking_full_evaluation_graph_l Z map pool
  obtainₛ R, _rel, edges := ⟪p, q ∈ D | Dj_ext_edge_d(κ,j,p,q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read p q x y (px : Rd_entry_d p x V) (qy : Rd_entry_d q y V) :
      Rd_entry_d p q R ↔ M.mem x y := by
    obtain_dep ⟨f, fG, ξ, ξlam, ftag, f', ff', ξx⟩ := (eval p x).mp px
    obtain_dep ⟨g, gG, η, ηlam, gtag, g', gg', ηy⟩ := (eval q y).mp qy
    let a : Dj_term_m G lam := ⟨f, ξ, fG, ξlam⟩
    let b : Dj_term_m G lam := ⟨g, η, gG, ηlam⟩
    obtain_dep ⟨U, uA, rows⟩ := matrix f g fG gG
    obtain_dep ⟨U', _, uu'⟩ := map.inject.1.2.2 U uA
    have fFn := ((pool.read f).mp fG).1
    have gFn := ((pool.read g).mp gG).1
    have target := stacking_membership_matrix_image_l Z map ff' gg' uu'
      (fun i ik l lk z w _ _ iz lw => (rows i ik l lk).trans (dj_apply_iff_l fFn gFn iz lw M.mem))
    have left : Rd_entry_d p q R ↔ a.test b κ j M.mem := (edges p q).trans
      ((and_iff_right (fnV.bound_l px).1).trans
        ((and_iff_right (fnV.bound_l qy).1).trans (Dj_term_m.test_iff_l (x := a) (y := b) ftag gtag)))
    exact left.trans ((frame.read_l Z ξlam ηlam uu' rows).trans
      (target ξ ξlam η ηlam x (fnV.bound_l px).2 y (fnV.bound_l qy).2 ξx ηy))
  obtain_dep ⟨S, wf, membership⟩ := wf_membership_l Z B
  have wfR : Wf_rel_d D R := wf_of_map_l Z wf fnV (fun p q x y pq px qy =>
    (membership x y).mpr ⟨(fnV.bound_l px).2, (fnV.bound_l qy).2, (read p q x y px qy).mp pq⟩)
  obtain_dep ⟨T, F, collapse⟩ := wc_map_exists_l Z wfR
  exact ⟨D, V, R, T, F, prod, fnV, eval, edges, read, collapse⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
