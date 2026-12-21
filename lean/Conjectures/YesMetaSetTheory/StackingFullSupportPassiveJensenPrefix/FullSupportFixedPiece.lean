import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportFactorCoordinates
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 原栈可枚举初段在全长因子下的固定性

由原层的小单射构造层内枚举。枚举在栈像中的值属于原求值图，
因此其传递载体由因子逐点固定，且正是主嵌入的对应像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_jensen_index_enumeration_l {a E A κ U f : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) (κA : M.mem κ A)
    (uA : M.mem U A) (fA : M.mem f A) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U κ) :
    ∃ e, M.mem e A ∧ Fn0_d κ A e ∧
      ∀ y, M.mem y U → ∃ i, M.mem i κ ∧ Rd_entry_d i y e := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  obtain_dep ⟨C, cA, insert⟩ := rd_insert_closed_l (ZF.modelsKP Z) closed uA κA
  let ρ : Env M 3 := ⟨Fin.cases U (Fin.cases f (fun _ => κ)), fun _ => κ⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.conj (.neg (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 4))))
        (Formula.extensionalEq (.bound 1) (.bound 4)))
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..)
      (.conj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.atom ..)) }
  have read (i y : M.Domain) : φ.denote ρ y i ↔
      Rd_entry_d y i f ∨ ((¬ ∃ v, M.mem v U ∧ Rd_entry_d v i f) ∧ y = κ) := by
    simp only [schema_read, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨e, eA, fn, chosen⟩ := ja_uniform_l Z oa lev κA cA φ ρ
    (Fin.cases uA (Fin.cases fA (fun _ => κA))) (by
      intro i _
      by_cases hasPreimage : ∃ v, M.mem v U ∧ Rd_entry_d v i f
      · obtain ⟨v, vU, vi⟩ := hasPreimage
        exact ⟨v, (insert v).mpr (.inl vU), (read i v).mpr (.inl vi)⟩
      · exact ⟨κ, (insert κ).mpr (.inr rfl), (read i κ).mpr (.inr ⟨hasPreimage, rfl⟩)⟩)
  refine ⟨e, eA, fn.mono_target_l (tr C cA), ?_⟩
  intro y yU
  obtain_dep ⟨i, iκ, yi⟩ := inj.1.2.2 y yU
  obtain_dep ⟨v, _, iv⟩ := fn.2.1 i iκ
  rcases (read i v).mp (chosen i v iv) with vi | ⟨absent, _⟩
  · have equal := inj.2 v y i vi yi
    exact ⟨i, iκ, equal ▸ iv⟩
  · exact (absent ⟨y, yU, yi⟩).elim

/-- For a transitive source piece with an injection into κ in the original
Jensen stage, the full-support factor fixes its image and all members of that
image. The principal embedding sends the source piece to this same set. -/
theoremₛ stacking_full_support_fixed_piece_l
    {κ lam A B j a E G D V R T F p h U W : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (inject : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B)
    (member : ∀ x y u v, Rd_entry_d x u h → Rd_entry_d y v h → (M.mem x y ↔ M.mem u v))
    (factor : ∀ x y, Rd_entry_d x y h ↔ ∃ t, M.mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t y V)
    (eval : ∀ t y, Rd_entry_d t y V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
      KPair_d M t f ξ ∧ ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ y g)
    (compose : It_comp_d p h j)
    (uw : Rd_entry_d U W j) (trU : M.TransitiveSet U)
    (small : ∃ f, M.mem f A ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U κ) :
    M.MemberSubset W T ∧ (∀ y, M.mem y W → Rd_entry_d y y h) ∧
      Rd_entry_d W W h ∧ Rd_entry_d U W p := by
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have uA := map.inject.1.input_mem_of_pairMember uw
  obtain_dep ⟨f, fA, code⟩ := small
  obtain_dep ⟨e, eA, formed, onto⟩ := stacking_jensen_index_enumeration_l Z oa lev κA uA fA code
  have eg := (pool.read e).mpr ⟨formed, eA⟩
  obtain_dep ⟨g, _, image⟩ := map.inject.1.2.2 e eA
  let φ : Formula 1 3 := Formula.forallMem (.bound 1)
    (Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 4)))
  let ρ (C U f : M.Domain) : Env M 3 :=
    ⟨Fin.cases C (Fin.cases U (fun _ => f)), fun _ => C⟩
  have read (C U f : M.Domain) : Formula.satisfies (ρ C U f) φ ↔
      ∀ y, M.mem y U → ∃ i, M.mem i C ∧ Rd_entry_d i y f := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have transfer := map.delta (φ := φ) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (ρ κ U e) (ρ lam W g) (Fin.cases (.inl map.move) (Fin.cases (.inl uw) (fun _ => .inl image)))
  have imageOnto := (read lam W g).mp (transfer.mp ((read κ U e).mpr onto))
  have cover (y : M.Domain) (hy : M.mem y W) : ∃ x, Rd_entry_d x y h := by
    obtain_dep ⟨i, ilam, iy⟩ := imageOnto y hy
    obtain ⟨t, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total e i
    have ty := (eval t y).mpr ⟨e, eg, i, ilam, tag, g, image, iy⟩
    have tD := (fn.bound_l ty).1
    obtain_dep ⟨x, _, tx⟩ := collapse.function.2.1 t tD
    exact ⟨x, (factor x y).mpr ⟨t, tD, tx, ty⟩⟩
  have trW : M.TransitiveSet W := by
    let η (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    have tr := map.delta (φ := Formula.isTransitive (.newest : Term 1))
      (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
      (η U) (η W) (fun _ => .inl uw)
    exact (Formula.satisfies_isTransitive_iff ..).mp
      (tr.mp ((Formula.satisfies_isTransitive_iff ..).mpr trU))
  obtain_dep ⟨wT, fixed⟩ := mem_embedding_fixed_l Z collapse.transitive inject member trW cover
  obtain_dep ⟨Q, uq, qw⟩ := (compose.2 U W).mp uw
  have eq : Q = W := Z.1.eq_of_same_members Q W fun x => by
    refine ⟨?_, fun xW => (member x Q x W (fixed x xW) qw).mpr xW⟩
    intro xQ
    have xT := collapse.transitive Q (inject.1.input_mem_of_pairMember qw) x xQ
    obtain_dep ⟨y, _, xy⟩ := inject.1.2.2 x xT
    have yW := (member x Q y W xy qw).mp xQ
    exact (inject.2 x y y xy (fixed y yW)).symm ▸ yW
  exact ⟨wT, fixed, eq ▸ qw, eq ▸ uq⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
