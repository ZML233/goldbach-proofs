import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderJensenCoordinates
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! # 原逆坍塌的临界点给出短扩张子的有界坐标

源层不能把临界点单射到更小序数的方块。目标中临界点处所得的值
是一个固定序数对，反射其有界原像存在式就会违反图像的单射性。
因此切点处的共同投影坐标可以由实际原限制图得到。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 限制原逆坍塌的定义域，保留原栈与原栈像作为有界公式的参数。 -/
theoremₛ stacking_stack_map_of_restriction_l
    {ω P T k p t R S κ γ A B j : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p t P T k)
    (move : Rd_entry_d κ γ k) (stack : Rd_entry_d A B k) (κA : M.mem κ A)
    (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) j k A) : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j := by
  have sub : M.MemberSubset A P := trP A (map.1.1.input_mem_of_pairMember stack)
  have fn := fn0_of_function_l (ZF.modelsKP Z) (restrict.isSetFunctionFromTo map.1.1 sub)
  have retarget : Fn0_d A B j := fn.retarget_l (by
    intro x y xy
    have h := (restrict.2 x y).mp xy
    exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst h.2 stack).mp h.1)
  refine ⟨⟨fn0_function_l (ZF.modelsKP Z) retarget, ?_⟩, (restrict.2 κ γ).mpr ⟨κA, move⟩, ?_⟩
  · intro x y w xw yw
    exact map.1.2 x y w ((restrict.2 x w).mp xw).2 ((restrict.2 y w).mp yw).2
  · intro n φ hd hc ρ σ par
    apply smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trP trT src dst map φ hc hd ρ σ
    intro i
    rcases par i with edge | ⟨h, g⟩
    · exact ((restrict.2 _ _).mp edge).2
    · rw [h, g]
      exact stack

private theoremₛ stacking_critical_square_fixed_l
    {κ γ A B j η Q V : M.Domain} (map : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j)
    (trA : M.TransitiveSet A) (oκ : M.IsOrdinal κ) (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (ηκ : M.mem η κ) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q η η) (qA : M.mem Q A)
    (qv : Rd_entry_d Q V j) : ∀ y, M.mem y V → Rd_entry_d y y j := by
  let φ : Formula 1 2 := sh_product_m (.bound 0) (.bound 1) (.bound 1)
  let ρ (q : M.Domain) : Env M 2 := ⟨Fin.cases q (fun _ => η), fun _ => η⟩
  have read q : Formula.satisfies (ρ q) φ ↔ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) q η η :=
    sh_product_sat_l (ZF.modelsKP Z) (ρ q) (.bound 0) (.bound 1) (.bound 1)
  have sent := map.delta (φ := φ) (sh_product_delta_l ..)
    (sh_product_m_freeClosed _ _ _ rfl rfl rfl) (ρ Q) (ρ V)
    (Fin.cases (.inl qv) (fun _ => .inl (fixed η ηκ)))
  have image := (read V).mp (sent.mp ((read Q).mpr sq))
  intro y yV
  obtain_dep ⟨a, aη, b, bη, code⟩ := (image y).mp yV
  have yQ := (sq y).mpr ⟨a, aη, b, bη, code⟩
  have fa := fixed a (oκ.transitive η ηκ a aη)
  have fb := fixed b (oκ.transitive η ηκ b bη)
  obtain_dep ⟨v, _, yv⟩ := map.inject.1.2.2 y (trA Q qA y yQ)
  let ψ : Formula 1 3 := kpair0_m (.bound 0) (.bound 1) (.bound 2)
  let σ (w : M.Domain) : Env M 3 := ⟨Fin.cases w (Fin.cases a (fun _ => b)), fun _ => a⟩
  have pairRead w : Formula.satisfies (σ w) ψ ↔ KPair_d M w a b := kpair0_sat_l Z.1 ..
  have moved := map.delta (φ := ψ) (kpair0_delta_l ..) (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
    (σ y) (σ v) (Fin.cases (.inl yv) (Fin.cases (.inl fa) (fun _ => .inl fb)))
  have vPair := (pairRead v).mp (moved.mp ((pairRead y).mpr code))
  exact kpair_unique_l M Z.1 vPair code ▸ yv

include Z in
/-- 定义在临界点上的源函数无法单射到较小的序数方块。 -/
theoremₛ Stacking_stack_map_d.critical_no_smaller_square_l
    {κ γ A B j η Q f : M.Domain} (map : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j)
    (trA : M.TransitiveSet A) (oκ : M.IsOrdinal κ) (above : M.mem κ γ)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (ηκ : M.mem η κ) (qA : M.mem Q A) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q η η)
    (fA : M.mem f A) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f κ Q) : False := by
  obtain_dep ⟨V, _, qv⟩ := map.inject.1.2.2 Q qA
  obtain_dep ⟨g, _, fg⟩ := map.inject.1.2.2 f fA
  let σ (d U e : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases U (fun _ => e)), fun _ => d⟩
  let φ : Formula 1 3 := co_inj0_m (.bound 0) (.bound 1) (.bound 2)
  have read d U e : Formula.satisfies (σ d U e) φ ↔ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e d U :=
    (co_inj0_sat_l Z.1 (σ d U e) (.bound 0) (.bound 1) (.bound 2)).trans (co_inj0_iff_l (ZF.modelsKP Z))
  have moved := map.delta (φ := φ) (co_inj0_delta_l ..) (co_inj0_m_freeClosed _ _ _ rfl rfl rfl)
    (σ κ Q f) (σ γ V g) (Fin.cases (.inl map.move) (Fin.cases (.inl qv) (fun _ => .inl fg)))
  have image := (read γ V g).mp (moved.mp ((read κ Q f).mpr inj))
  obtain_dep ⟨y, yV, κy⟩ := image.1.2.2 κ above
  have yy := stacking_critical_square_fixed_l Z map trA oκ fixed ηκ sq qA qv y yV
  let ψ : Formula 1 3 := .existsMem (.bound 0) (rd_entry0_m .newest (.bound 3) (.bound 2))
  let ρ (d e v : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases e (fun _ => v)), fun _ => d⟩
  have readExists d e v : Formula.satisfies (ρ d e v) ψ ↔ ∃ x, M.mem x d ∧ Rd_entry_d x v e := by
    simp only [ψ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  have closed : ψ.FreeClosed := (Formula.existsMem_freeClosed _ _).mpr
    ⟨rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have pull := map.delta (φ := ψ) (.existsMem _ (rd_entry0_delta_l ..))
    closed (ρ κ f y) (ρ γ g y)
    (Fin.cases (.inl map.move) (Fin.cases (.inl fg) (fun _ => .inl yy)))
  obtain_dep ⟨x, xκ, xy⟩ := (readExists κ f y).mp
    (pull.mpr ((readExists γ g y).mpr ⟨κ, above, κy⟩))
  let χ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 2) (.bound 1)
  have readEdge d e v : Formula.satisfies (ρ d e v) χ ↔ Rd_entry_d d v e := rd_entry0_sat_l Z.1 ..
  have push := map.delta (φ := χ) (rd_entry0_delta_l ..) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ x f y) (ρ x g y) (Fin.cases (.inl (fixed x xκ)) (Fin.cases (.inl fg) (fun _ => .inl yy)))
  have xy' := (readEdge x g y).mp (push.mp ((readEdge x f y).mpr xy))
  have equal := image.2 x κ y xy' κy
  exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (equal ▸ xκ)

/-- 同一逆坍塌和原源层给出短支撑的共同投影，临界像无需是强极限。 -/
theoremₛ Stacking_stack_map_d.critical_cutpoint_directed_l
    {ω κ γ A B j a E α : M.Domain} (map : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (lim : M.IsLimitOrdinal κ) (oγ : M.IsOrdinal γ) (above : M.mem κ γ)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j) (cut : Je_cutpoint_d A κ γ j α) :
    Dj_directed_d κ α j := by
  have frame := map.frame_l Z oa lev
  have κA := map.inject.1.input_mem_of_pairMember map.move
  obtain_dep ⟨G, en⟩ := ja_en_square_cases_l Z hw oa lev lim κA
  rcases en.square with ⟨Q, qA, sq, bij⟩ | ⟨η, Q, ηκ, qA, sq, inj⟩
  · obtain_dep ⟨p, q, h, pA, qA', hA, fp, fq, fh, bounded⟩ :=
      frame.coordinate_bound_l Z lim.1 qA en.inside sq en.rows bij
    exact je_cutpoint_directed_l Z frame oγ cut pA qA' hA fp fq fh bounded
  · exact (map.critical_no_smaller_square_l Z (ja_value_trans_l (ZF.models_kpi_l Z) lev) lim.1
      above fixed ηκ qA sq en.inside inj).elim

end YesMetaZFC.SetTheory.InnerModel.Stacking
