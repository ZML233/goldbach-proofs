import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportCollapse

/-! # 全长坍塌到栈像的因子

相等测试的原矩阵沿同一限制图搬入栈像。坍塌值与实际求值有同一
相等判据，因此同一代表的两条边定义从坍塌载体到栈像的单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_equality_matrix_image_l
    {κ lam A B j f g f' g' U U' : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (ff' : Rd_entry_d f f' j) (gg' : Rd_entry_d g g' j) (uu' : Rd_entry_d U U' j)
    (source : ∀ i, M.mem i κ → ∀ l, M.mem l κ → ∀ x, M.mem x A → ∀ y, M.mem y A →
      Rd_entry_d i x f → Rd_entry_d l y g → (Rd_entry_d i l U ↔ x = y)) :
    ∀ i, M.mem i lam → ∀ l, M.mem l lam → ∀ x, M.mem x B → ∀ y, M.mem y B →
      Rd_entry_d i x f' → Rd_entry_d l y g' → (Rd_entry_d i l U' ↔ x = y) := by
  let φ : Formula 1 5 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (Formula.forallMem (.bound 3) (Formula.forallMem (.bound 4)
      (.imp (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))
        (rd_entry0_m (.bound 2) .newest (.bound 7)))
        (.iff (rd_entry0_m (.bound 3) (.bound 2) (.bound 8))
          (Formula.extensionalEq (.bound 1) .newest))))))
  let ρ (a b f g r : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases f (Fin.cases g (fun _ => r)))), fun _ => a⟩
  have read a b f g r : Formula.satisfies (ρ a b f g r) φ ↔
      ∀ i, M.mem i a → ∀ l, M.mem l a → ∀ x, M.mem x b → ∀ y, M.mem y b →
        (Rd_entry_d i x f ∧ Rd_entry_d l y g) → (Rd_entry_d i l r ↔ x = y) := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_iff_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have closed : φ.FreeClosed := by
    simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed, Formula.extensionalEq_freeClosed_iff]
  have transfer := map.delta (φ := φ)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
        (.iff (rd_entry0_delta_l ..) (.atom ..)))))))
    closed (ρ κ A f g U) (ρ lam B f' g' U')
    (Fin.cases (.inl map.move) (Fin.cases (.inr ⟨rfl, rfl⟩) (Fin.cases (.inl ff')
      (Fin.cases (.inl gg') (fun _ => .inl uu')))))
  have target := (read lam B f' g' U').mp (transfer.mp ((read κ A f g U).mpr
    (fun i ik l lk x xa y ya h => source i ik l lk x xa y ya h.1 h.2)))
  exact fun i ik l lk x xb y yb ix ly => target i ik l lk x xb y yb ⟨ix, ly⟩

/-- 在生成元使用的同一张坍塌图上，构造进入栈像的因子。因子逐行
    复原真实求值，并保持和反映隶属。 -/
theoremₛ stacking_full_support_factor_l {κ lam A B j G D V R T F : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j) (fn : Fn0_d D B V)
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F) (collapse : Wc_map_d D R T F)
    (eval : ∀ p x, Rd_entry_d p x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M p f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g)
    (edges : ∀ p q, Rd_entry_d p q R ↔ M.mem p D ∧ M.mem q D ∧ Dj_ext_edge_d κ j p q)
    (read : ∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y)) :
    ∃ h, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B ∧
      (∀ x a, Rd_entry_d x a h ↔ ∃ p, M.mem p D ∧ Rd_entry_d p x F ∧ Rd_entry_d p a V) ∧
      ∀ x y a b, Rd_entry_d x a h → Rd_entry_d y b h → (M.mem x y ↔ M.mem a b) := by
  have compare {p q x y a b : M.Domain}
      (px : Rd_entry_d p x F) (qy : Rd_entry_d q y F)
      (pa : Rd_entry_d p a V) (qb : Rd_entry_d q b V) :
      (x = y ↔ a = b) ∧ (M.mem x y ↔ M.mem a b) := by
    obtain_dep ⟨f, fG, ξ, ξlam, ftag, f', ff', ξa⟩ := (eval p a).mp pa
    obtain_dep ⟨g, gG, η, ηlam, gtag, g', gg', ηb⟩ := (eval q b).mp qb
    let s : Dj_term_m G lam := ⟨f, ξ, fG, ξlam⟩
    let t : Dj_term_m G lam := ⟨g, η, gG, ηlam⟩
    have sx : s.value F x := ⟨p, ftag, px⟩
    have ty : t.value F y := ⟨q, gtag, qy⟩
    obtain_dep ⟨U, uA, matrix⟩ := real.equal f g fG gG
    obtain_dep ⟨U', _, uu'⟩ := map.inject.1.2.2 U uA
    have equal := stacking_equality_matrix_image_l Z map ff' gg' uu'
      (fun i ik l lk u v _ _ iu lv =>
        (matrix i ik l lk).trans (dj_apply_iff_l (real.functions f fG) (real.functions g gG) iu lv Eq))
    have pBound := fn.bound_l pa
    have qBound := fn.bound_l qb
    have criterion : s.test t κ j Eq ↔ a = b :=
      (real.read_l Z ξlam ηlam uu' matrix).trans (equal ξ ξlam η ηlam a pBound.2 b qBound.2 ξa ηb)
    have relation : Rd_entry_d p q R ↔ s.test t κ j M.mem :=
      (edges p q).trans ((and_iff_right pBound.1).trans
        ((and_iff_right qBound.1).trans (Dj_term_m.test_iff_l (x := s) (y := t) ftag gtag)))
    exact ⟨(real.eq_l Z sx ty).trans criterion,
      (real.member_l Z sx ty).trans (relation.symm.trans (read p q a b pa qb))⟩
  obtainₛ h, fnH, spec := ⟪x ∈ T ↦ a ∈ B | ∃ p ∈ D, rd_entry0_sat_l(p,x,F) ∧
    rd_entry0_sat_l(p,a,V)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x xT
    obtain_dep ⟨p, pD, px⟩ := collapse.onto x xT
    obtain_dep ⟨a, _, pa⟩ := fn.2.1 p pD
    exact ⟨a, p, pD, px, pa⟩
  case unique =>
    rintro x _ a b ⟨p, _, px, pa⟩ ⟨q, _, qx, qb⟩
    exact (compare px qx pa qb).1.mp rfl
  case bound =>
    rintro x a _ ⟨p, _, _, pa⟩
    exact (fn.bound_l pa).2
  have rows x a : Rd_entry_d x a h ↔ ∃ p, M.mem p D ∧ Rd_entry_d p x F ∧ Rd_entry_d p a V :=
    (spec x a).trans ⟨And.right, fun ⟨p, pD, px, pa⟩ =>
      ⟨(collapse.function.bound_l px).2, p, pD, px, pa⟩⟩
  refine ⟨h, ⟨fnH, ?_⟩, rows, ?_⟩
  · intro x y a xa ya
    obtain_dep ⟨p, _, px, pa⟩ := (rows x a).mp xa
    obtain_dep ⟨q, _, qy, qa⟩ := (rows y a).mp ya
    exact (compare px qy pa qa).1.mpr rfl
  · intro x y a b xa yb
    obtain_dep ⟨p, _, px, pa⟩ := (rows x a).mp xa
    obtain_dep ⟨q, _, qy, qb⟩ := (rows y b).mp yb
    exact (compare px qy pa qb).2

end YesMetaZFC.SetTheory.InnerModel.Stacking
