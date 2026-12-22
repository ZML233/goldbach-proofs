import YesMetaZFC.Model.SetTheory.Reflection.ReflectedRankReals
import YesMetaZFC.SetTheory.Card.Cofinality.Composition
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # Stacking 定理 3.4 的折叠栈共尾数

沿同一个原逆坍塌拉回栈序列，再取每行载体的实际序数部分。原高度的严格
增长由可反射的序数差见证。逐点搬运原共尾列的严格上界，得到折叠栈的背景
共尾数等式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Heights

variable (Z : M.Models ZF)

private theoremₛ stacking_ordinal_difference_l
    {ω P T p R c S k A B A' B' : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) c T S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p c P T k)
    (aEdge : Rd_entry_d A A' k) (bEdge : Rd_entry_d B B' k) :
    (∃ x, M.mem x B ∧ M.IsOrdinal x ∧ ¬ M.mem x A) ↔
      ∃ x, M.mem x B' ∧ M.IsOrdinal x ∧ ¬ M.mem x A' := by
  let φ : Formula 1 2 := Formula.existsMem (.bound 1)
    (.conj (KP.ord0_m .newest) (.neg (.mem .newest (.bound 1))))
  let ρ (U V : M.Domain) : Env M 2 := ⟨Fin.cases U (fun _ => V), fun _ => U⟩
  have read (U V : M.Domain) : Formula.satisfies (ρ U V) φ ↔
      ∃ x, M.mem x V ∧ M.IsOrdinal x ∧ ¬ M.mem x U := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z),
      Definitional.Term.eval_newest, Term.eval_bound] <;> rfl
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trP trT src dst map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.existsMem _ (.conj (KP.ord0_delta_l _) (.neg (.mem ..))))
    (ρ A B) (ρ A' B') (Fin.cases aEdge (fun _ => bEdge))
  exact (read A B).symm.trans (transport.trans (read A' B'))

private theoremₛ stacking_height_lt_of_ordinal_difference_l (hKP : M.Models KP)
    {a b A B : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ha : Ra_height_d a A) (hb : Ra_height_d b B)
    (diff : ∃ x, M.mem x B ∧ M.IsOrdinal x ∧ ¬ M.mem x A) : M.mem a b := by
  obtain ⟨x, xB, ox, outside⟩ := diff
  have xb := (hb x).mpr ⟨xB, ox⟩
  have notXa : ¬ M.mem x a := fun xa => outside ((ha x).mp xa).1
  rcases KP.ordinal_trichotomy_l hKP oa ob with eq | ab | ba
  · exact (notXa (eq.symm ▸ xb)).elim
  · exact ab
  · exact (notXa (oa.transitive b ba x xb)).elim

end Heights

variable (C : M.Models ZFC)

/-- 从原壳的逆坍塌恢复原栈序列的完整逐行图。其序数部分形成一个同长的
    严格递增共尾列，因而原栈和折叠栈有同一个背景共尾数。 -/
theoremₛ stacking_regular_collapse_cofinality_l
    {ω η κ X P f k p R c T S Stack targetStack lam δ rows heights : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k)
    (collapse : Mc_iso_d X P f) (reverse : ∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f)
    (ordκ : M.IsOrdinal κ) (ηκ : M.mem η κ) (fixed : ∀ x, M.mem x κ → Rd_entry_d x x k)
    (stackEdge : Rd_entry_d Stack targetStack k)
    (olam : M.IsOrdinal lam) (stackHeight : Ra_height_d lam Stack)
    (targetHeight : Ra_height_d δ targetStack) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η δ)
    (rowsX : M.mem rows X) (seq : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rows η)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) heights η δ)
    (row : ∀ i A, Rd_entry_d i A rows → M.TransitiveSet A ∧
      ∀ a, Rd_entry_d i a heights → Ra_height_d a A) :
    ∃ F G, Rd_entry_d F rows k ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η ∧
      (∀ i A, Rd_entry_d i A F ↔ ∃ B, Rd_entry_d i B rows ∧ Rd_entry_d A B k) ∧
      (∀ i a, Rd_entry_d i a G ↔ M.mem i η ∧ ∃ A, Rd_entry_d i A F ∧ Ra_height_d a A) ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η lam := by
  obtain_dep ⟨F, _, rowsF⟩ := collapse.function.2.1 rows rowsX
  have fRows := (reverse rows F).mpr rowsF
  have fixedIndex (i : M.Domain) (hi : M.mem i η) : Rd_entry_d i i k :=
    fixed i (ordκ.transitive η ηκ i hi)
  obtain ⟨fFn, fDom⟩ := Smap_d.function_preimage_l (ZFC.models_zf_l C) hw trP trT src dst map
    (fixed η ηκ) fRows seq.2.1 seq.2.2
  have entries i A : Rd_entry_d i A F ↔ ∃ B, Rd_entry_d i B rows ∧ Rd_entry_d A B k := by
    constructor
    · intro iA
      have hi := (fDom i).mpr ⟨A, iA⟩
      obtain_dep ⟨B, iB⟩ := (seq.2.2 i).mp hi
      obtain_dep ⟨a, ia, aB⟩ := map.value_preimage_l (ZFC.models_zf_l C) hw trP trT src dst
        (fixedIndex i hi) fRows seq.2.1 iB
      exact ⟨B, iB, (fFn.2 i a A ia iA) ▸ aB⟩
    · rintro ⟨B, iB, AB⟩
      have hi := (seq.2.2 i).mpr ⟨B, iB⟩
      exact (map.entry_l (ZFC.models_zf_l C) hw trP trT src dst (fixedIndex i hi) AB fRows).mpr iB
  have rowTrans {i A : M.Domain} (iA : Rd_entry_d i A F) : M.TransitiveSet A := by
    obtain_dep ⟨B, iB, AB⟩ := (entries i A).mp iA
    have trB := (row i B iB).1
    intro x xA y yx
    have xP := trP A (map.1.1.input_mem_of_pairMember AB) x xA
    obtain_dep ⟨x', _, xx'⟩ := map.1.1.2.2 x xP
    obtain_dep ⟨y', _, yy'⟩ := map.1.1.2.2 y (trP x xP y yx)
    exact (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst yy' AB).mpr (trB x'
      ((map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst xx' AB).mp xA) y'
      ((map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst yy' xx').mp yx))
  have rowOrdinal {i A a : M.Domain} (iA : Rd_entry_d i A F) (ha : Ra_height_d a A) :
      M.IsOrdinal a := by
    obtain_dep ⟨b, ob, hb⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) (rowTrans iA)
    have eq := (ZFC.models_zf_l C).1.eq_of_same_members b a (fun x => (hb x).trans (ha x).symm)
    exact eq ▸ ob
  have rowBelow {i A a : M.Domain} (iA : Rd_entry_d i A F) (ha : Ra_height_d a A) :
      M.mem a lam := by
    obtain_dep ⟨B, iB, AB⟩ := (entries i A).mp iA
    have iη := (fDom i).mpr ⟨A, iA⟩
    obtain_dep ⟨b, bδ, ib⟩ := cofinal.isSetFunctionFromTo.2.2 i iη
    obtain ⟨bStack, ob⟩ := (targetHeight b).mp bδ
    have hB := (row i B iB).2 b ib
    have outside : ¬ M.mem b B := fun bB => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) b ((hB b).mpr ⟨bB, ob⟩)
    have diff := (stacking_ordinal_difference_l (ZFC.models_zf_l C) hw trP trT src dst map AB stackEdge).mpr
      ⟨b, bStack, ob, outside⟩
    exact stacking_height_lt_of_ordinal_difference_l (ZF.modelsKP (ZFC.models_zf_l C)) (rowOrdinal iA ha) olam ha stackHeight diff
  obtainₛ G, gFn, gRead := ⟪i ∈ η ↦ a ∈ lam |
    ∃ A, Rd_entry_d(i, A, F) ∧ Ra_height_d(a, A)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case total =>
    intro i hi
    obtain_dep ⟨A, iA⟩ := (fDom i).mp hi
    obtain_dep ⟨a, _, ha⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) (rowTrans iA)
    exact ⟨a, A, iA, ha⟩
  case unique =>
    intro i _ a b ha hb
    obtain ⟨A, iA, hA⟩ := ha
    obtain ⟨B, iB, hB⟩ := hb
    have eq := fFn.2 i B A iB iA
    exact (ZFC.models_zf_l C).1.eq_of_same_members a b (fun x => (hA x).trans ((eq ▸ hB) x).symm)
  case bound =>
    intro i a _ ha
    obtain ⟨A, iA, hA⟩ := ha
    exact rowBelow iA hA
  have ordinalValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η := by
    refine ⟨⟨seq.1, gFn.1, gFn.2.1⟩, ?_⟩
    intro i _ a ia
    obtain ⟨_, A, iA, ha⟩ := (gRead i a).mp ia
    exact rowOrdinal iA ha
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η := by
    refine ⟨ordinalValues, ?_⟩
    intro i iη j jη ij a b ia jb
    obtain ⟨_, A, iA, ha⟩ := (gRead i a).mp ia
    obtain ⟨_, B, jB, hb⟩ := (gRead j b).mp jb
    obtain_dep ⟨A', iA', AA'⟩ := (entries i A).mp iA
    obtain_dep ⟨B', jB', BB'⟩ := (entries j B).mp jB
    obtain_dep ⟨u, uδ, iu⟩ := cofinal.isSetFunctionFromTo.2.2 i iη
    obtain_dep ⟨v, _, jv⟩ := cofinal.isSetFunctionFromTo.2.2 j jη
    have ou := cofinal.isLimitOrdinal.1.mem uδ
    have hu := (row i A' iA').2 u iu
    have hv := (row j B' jB').2 v jv
    have uB' := ((hv u).mp (cofinal.isIncreasing.2 i iη j jη ij u v iu jv)).1
    have unA' : ¬ M.mem u A' := fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) u ((hu u).mpr ⟨h, ou⟩)
    have diff := (stacking_ordinal_difference_l (ZFC.models_zf_l C) hw trP trT src dst map AA' BB').mpr
      ⟨u, uB', ou, unA'⟩
    exact stacking_height_lt_of_ordinal_difference_l (ZF.modelsKP (ZFC.models_zf_l C)) (rowOrdinal iA ha) (rowOrdinal jB hb) ha hb diff
  obtain ⟨U, uRange, uUnion⟩ := cofinal.isLimit.2.2
  have above (a : M.Domain) (alam : M.mem a lam) : ∃ i b, Rd_entry_d i b G ∧ M.mem a b := by
    obtain ⟨aStack, oa⟩ := (stackHeight a).mp alam
    have aP := trP Stack (map.1.1.input_mem_of_pairMember stackEdge) a aStack
    obtain_dep ⟨a', _, aa'⟩ := map.1.1.2.2 a aP
    have a'Stack := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa' stackEdge).mp aStack
    have oa' := map.ordinal_l (ZFC.models_zf_l C) hw trP trT src dst aa' oa
    have a'δ := (targetHeight a').mpr ⟨a'Stack, oa'⟩
    obtain ⟨d, dU, a'd⟩ := (uUnion a').mp a'δ
    obtain ⟨i, id⟩ := (uRange d).mp dU
    have iη := cofinal.isSetFunctionFromTo.input_mem_of_pairMember id
    obtain ⟨b, _, ib⟩ := gFn.2.2 i iη
    obtain ⟨_, B, iB, hb⟩ := (gRead i b).mp ib
    obtain ⟨B', iB', BB'⟩ := (entries i B).mp iB
    have a'B' := (((row i B' iB').2 d id a').mp a'd).1
    have aB := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa' BB').mpr a'B'
    exact ⟨i, b, ib, (hb a).mpr ⟨aB, oa⟩⟩
  have limη := cofinal.length_isLimitOrdinal (ZFC.models_zf_l C)
  have neLam : ∃ b, M.mem b lam := by
    obtain ⟨i, iη⟩ := limη.2.1
    obtain ⟨b, blam, _⟩ := gFn.2.2 i iη
    exact ⟨b, blam⟩
  have lim : M.IsLimitOrdinal lam := ⟨olam, neLam, fun a alam => by
    obtain ⟨_, b, ib, ab⟩ := above a alam
    exact ⟨b, gFn.output_mem_of_pairMember ib, ab⟩⟩
  obtainₛ V, vRange := ⟪ranₛ(G)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have vUnion : M.IsUnionOf lam V := fun a => ⟨fun alam => by
    obtain ⟨i, b, ib, ab⟩ := above a alam
    exact ⟨b, (vRange b).mpr ⟨i, ib⟩, ab⟩,
    fun ⟨b, bV, ab⟩ => by
      obtain ⟨i, ib⟩ := (vRange b).mp bV
      exact olam.transitive b (gFn.output_mem_of_pairMember ib) a ab⟩
  have cofinalG : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam :=
    ⟨lim, increasing, ⟨olam, ordinalValues, V, vRange, vUnion⟩,
      fun _ _ _ e => gFn.output_mem_of_pairMember e⟩
  obtain ⟨ν, hνη⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) limη
  have eq := Structure.IsCofinality.idempotent (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) cf hνη
  have reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η := eq ▸ hνη
  exact ⟨F, G, fRows, ⟨seq.1, fFn, fDom⟩, entries, gRead, cofinalG,
    cf_regular_length_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C reg cofinalG⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
