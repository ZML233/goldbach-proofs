import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.CofinalCollapse

/-! # 同一相对码的两种长度给出相容的实际后继图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原码的相对层实现保留同一个原长项商、实际坍塌、后继图与生成元。
    较早支撑用于在两段真实坍塌中逐点比较。 -/
structure SharpSeedCodeStage_m (ω B T Δ seedSet α : M.Domain) where
  indexOrdinal : M.IsOrdinal α
  laterLimit : ∀ i : (fun X : M.Domain => {x // M.mem x X}) α, ∃ j : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val j.val ∧ M.IsLimitOrdinal j.val
  U : M.Domain
  height : M.Domain
  graph : M.Domain
  layer : SharpSeedLayerMap_d Z seedSet U U height graph
  covers : M.MemberSubset α U
  moved : ∃ a b, M.IsOrdinal a ∧ Rd_entry_d a b graph ∧ b ≠ a
  quotient : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)
  nonempty : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)
  collapse : quotient.model.Domain → (rt_model_l U nonempty).Domain
  onto : Function.Surjective collapse
  member : ∀ x y, quotient.model.mem x y ↔ M.mem (collapse x).val (collapse y).val
  next : (fun X : M.Domain => {x // M.mem x X}) α → (fun X : M.Domain => {x // M.mem x X}) α
  nextSpec : ∀ i, M.SuccessorOf (next i).val i.val
  shift : quotient.model.Domain → quotient.model.Domain
  elementary : Pe_d shift
  action : ∀ t, shift (quotient.term t) = quotient.term (bl_rename_m Z next t)
  graphRead : ∀ x, Rd_entry_d (collapse x).val (collapse (shift x)).val graph
  generatorOrdinal : ∀ i : (fun X : M.Domain => {x // M.mem x X}) α, M.IsOrdinal (collapse (quotient.term (.gen (.inr i)))).val
  generatorIncreasing : ∀ i j : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val j.val →
    M.mem (collapse (quotient.term (.gen (.inr i)))).val (collapse (quotient.term (.gen (.inr j)))).val
  generatorCofinal : ∀ a, M.mem a U → M.IsOrdinal a →
    ∃ i : (fun X : M.Domain => {x // M.mem x X}) α, M.mem a (collapse (quotient.term (.gen (.inr i)))).val
  shorten : ∀ (i : (fun X : M.Domain => {x // M.mem x X}) α), M.IsLimitOrdinal i.val → ∀ t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T,
    quotient.model.mem (quotient.term t) (quotient.term (.gen (.inr i))) →
      ∃ s : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val s ∧ quotient.term s = quotient.term t

variable {ω B T Δ seedSet α β : M.Domain}

/-- 原项商间的初段包含同时固定共同的序数输入与移位结果。
    在同一个极限指标处取生成元，界住移位前后的两个取值。 -/
theoremₛ sharp_seed_code_stage_prefix_ordinal_l
    (wf : WellFounded M.mem)
    (left : SharpSeedCodeStage_m Z ω B T Δ seedSet α)
    (right : SharpSeedCodeStage_m Z ω B T Δ seedSet β)
    (sub : M.MemberSubset α β)
    (f : left.quotient.model.Domain → right.quotient.model.Domain) (fe : Pe_d f)
    (rename : ∀ t, f (left.quotient.term t) =
      right.quotient.term (bl_rename_m Z (fun j : (fun X : M.Domain => {x // M.mem x X}) α => ⟨j.val, sub j.val j.property⟩) t)) :
    ∀ a x y, M.IsOrdinal a → Rd_entry_d a x left.graph → Rd_entry_d a y right.graph → x = y := by
  let embed (i : (fun X : M.Domain => {x // M.mem x X}) α) : (fun X : M.Domain => {x // M.mem x X}) β := ⟨i.val, sub i.val i.property⟩
  let qA := left.quotient
  let qB := right.quotient
  intro a x y oa ax ay
  have aIn := left.layer.graph.input_mem_of_pairMember ax
  obtain ⟨r, ar⟩ := left.generatorCofinal a aIn oa
  obtain ⟨i, nextBelow, li⟩ := left.laterLimit (left.next r)
  have ri := (left.indexOrdinal.mem i.property).transitive _ nextBelow _ (left.nextSpec r).predecessor_mem
  let cut := right.collapse (qB.term (.gen (.inr (embed i))))
  have transitive : M.TransitiveSet cut.val := (right.generatorOrdinal (embed i)).transitive
  have capture (v : M.Domain) (hv : M.mem v cut.val) :
      ∃ t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B β T, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t ∧ (right.collapse (qB.term t)).val = v := by
    have vInside := right.layer.target_transitive cut.val cut.property v hv
    obtain ⟨q, hq⟩ := right.onto ⟨v, vInside⟩
    obtain ⟨s, rfl⟩ := qB.onto q
    have value : (right.collapse (qB.term s)).val = v := congrArg Subtype.val hq
    have low : qB.model.mem (qB.term s) (qB.term (.gen (.inr (embed i)))) :=
      (right.member _ _).mpr (show M.mem (right.collapse (qB.term s)).val cut.val from value.symm ▸ hv)
    obtain ⟨t, support, equal⟩ := right.shorten (embed i) li s low
    exact ⟨t, fun j hj => left.indexOrdinal.transitive i.val i.property j.val (support j hj),
      (congrArg (fun q => (right.collapse q).val) equal).trans value⟩
  obtain ⟨q, hq⟩ := left.onto ⟨a, aIn⟩
  have value : (left.collapse q).val = a := congrArg Subtype.val hq
  have bound : qA.model.mem q (qA.term (.gen (.inr r))) := (left.member _ _).mpr (value.symm ▸ ar)
  have lower : qA.model.mem (qA.term (.gen (.inr r))) (qA.term (.gen (.inr i))) :=
    (left.member _ _).mpr (left.generatorIncreasing r i ri)
  have upper : qA.model.mem (qA.term (.gen (.inr (left.next r)))) (qA.term (.gen (.inr i))) :=
    (left.member _ _).mpr (left.generatorIncreasing (left.next r) i nextBelow)
  obtain ⟨fix, compatible⟩ := sharp_em_collapse_successor_below_l Z qA qB left.collapse right.collapse sub
    wf left.layer.source_transitive left.onto left.member right.member left.next right.next
    left.nextSpec right.nextSpec f fe left.shift right.shift left.elementary rename left.action right.action
    r i transitive capture lower upper q bound
  have leftRead : Rd_entry_d a (left.collapse (left.shift q)).val left.graph :=
    value ▸ left.graphRead q
  have rightRead : Rd_entry_d a (right.collapse (right.shift (f q))).val right.graph :=
    (fix.trans value) ▸ right.graphRead (f q)
  exact (left.layer.graph.1.2 a _ _ ax leftRead).trans
    (compatible.symm.trans (right.layer.graph.1.2 a _ _ rightRead ay))

end YesMetaZFC.SetTheory.InnerModel
