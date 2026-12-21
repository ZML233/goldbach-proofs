import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 传递坍塌的序数前缀序型 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

/-- `A = X ∩ a` 上的实际成员良序 `R`，以及原坍塌 `F` 在 `A` 上的限制 `P`。 -/
structure McOrdinalSection_d (I : 𝒞.Interpretation M) (X F a v A R P : M.Domain) : Prop where
  cut : ∀ x, M.mem x A ↔ M.mem x X ∧ M.mem x a
  relation : ∀ x y, M.PairMember I x y R ↔ M.mem x A ∧ M.mem y A ∧ M.mem x y
  wellOrder : M.IsSetCodedWellOrder I R A
  restriction : ∀ x y, M.PairMember I x y P ↔ M.mem x A ∧ M.PairMember I x y F
  bijection : M.IsSetBijectionFromTo I P A v
  collapse : M.IsWellOrderCollapseFunction I P R A A
  range : M.IsRangeOf I v P
  ordinal : M.IsOrdinal v
  bounded : M.MemberSubset v a

/-- 实际壳坍塌在一个序数上的值就是壳中该序数的前缀序型。 -/
theoremₛ Mc_iso_d.ordinal_section_order_l (Z : M.Models ZF) {X B F a v : M.Domain}
    (iso : Mc_iso_d X B F) (tr : M.TransitiveSet B)
    (oa : M.IsOrdinal a) (av : Rd_entry_d a v F) :
    ∃ A R P, McOrdinalSection_d (kp_pair_l (ZF.modelsKP Z)) X F a v A R P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtainₛ A, cut := ⟪x ∈ X | x ∈ a⟫
  have AX : M.MemberSubset A X := fun x hx => ((cut x).mp hx).1
  have Aa : M.MemberSubset A a := fun x hx => ((cut x).mp hx).2
  obtain_dep ⟨R, _, relation, order, _⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I oa Aa
  have bounds := mc_value_ordinal_bound_l (ZF.models_kpi_l Z) oa
    (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tr av)
  obtainₛ P, restriction := ⟪F ↾ A⟫ using I
  have original := (iso.bijection_l k).1.1
  have restricted := restriction.isSetFunctionFromTo original AX
  have vB := (iso.function.bound_l av).2
  have reads {x y : M.Domain} (xy : M.PairMember I x y P) : Rd_entry_d x y F :=
    ((restriction.2 x y).mp xy).2
  have fn : M.IsSetFunctionFromTo I P A v := by
    refine ⟨restricted.1, restricted.2.1, fun x hx => ?_⟩
    obtain ⟨y, _, xy⟩ := restricted.2.2 x hx
    exact ⟨y, (iso.member x a y v (reads xy) av).mp (Aa x hx), xy⟩
  have onto : M.IsSetSurjectiveOnto I P A v := by
    intro y yv
    obtain ⟨x, xy⟩ := iso.onto y (tr v vB y yv)
    have hx := (cut x).mpr ⟨(iso.function.bound_l xy).1, (iso.member x a y v xy av).mpr yv⟩
    exact ⟨x, hx, (restriction.2 x y).mpr ⟨hx, xy⟩⟩
  have bij : M.IsSetBijectionFromTo I P A v :=
    ⟨⟨fn, fun x y z xz yz => iso.injective x y z (reads xz) (reads yz)⟩, onto⟩
  have collapse : M.IsWellOrderCollapseFunction I P R A A := by
    refine ⟨fn.1, fn.2.1, Structure.IsRelationInitialSegment.refl I R A, ?_⟩
    intro x hx y xy z
    constructor
    · intro zy
      have zv := bounds.1.transitive y (fn.output_mem_of_pairMember xy) z zy
      obtain ⟨p, hp, pz⟩ := onto z zv
      have px := (iso.member p x z y (reads pz) (reads xy)).mpr zy
      exact ⟨p, hp, (relation p x).mpr ⟨hp, hx, px⟩, pz⟩
    · rintro ⟨p, _, px, pz⟩
      exact (iso.member p x z y (reads pz) (reads xy)).mp ((relation p x).mp px).2.2
  have range : M.IsRangeOf I v P := fun y =>
    ⟨fun hy => (onto y hy).imp fun _ h => h.2, fun ⟨_, xy⟩ => fn.output_mem_of_pairMember xy⟩
  exact ⟨A, R, P, ⟨cut, relation, order, restriction.2, bij, collapse, range, bounds.1, bounds.2⟩⟩

theoremₛ McOrdinalSection_d.order_type_l {I : 𝒞.Interpretation M} {X F a v A R P w : M.Domain}
    (slice : McOrdinalSection_d I X F a v A R P) (Z : M.Models ZF) :
    M.IsWellOrderType I R A w ↔ w = v := by
  have typed : M.IsWellOrderType I R A v := ⟨P, slice.collapse, slice.range⟩
  obtain ⟨β, _, unique⟩ := ZF.wellOrderType_existsUnique Z I slice.wellOrder
  exact ⟨fun h => (unique w h).trans (unique v typed).symm, fun e => e.symm ▸ typed⟩

/-- 一个基数以下若已有同样多的前缀点，则实际前缀序型等于该基数。 -/
theoremₛ McOrdinalSection_d.eq_cardinal_l {I : 𝒞.Interpretation M} {X F a v A R P D : M.Domain}
    (slice : McOrdinalSection_d I X F a v A R P) (Z : M.Models ZF)
    (card : M.IsCardinal I a) (DX : M.MemberSubset D X) (Da : M.MemberSubset D a)
    (large : M.CardinalLessOrEqual I a D) : v = a := by
  let k := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l k slice.ordinal card.1 with eq | va | av
  · exact eq
  · have DA : M.MemberSubset D A := fun x hx => (slice.cut x).mpr ⟨DX x hx, Da x hx⟩
    obtain ⟨_, f⟩ := large
    obtain ⟨_, g⟩ := ZF.exists_inclusionInjection Z I DA
    obtain ⟨_, h⟩ := ZF.exists_compositionInjection Z I f g
    exact (ZF.cardinal_not_le_member_l I Z card va
      (ZF.exists_compositionInjection Z I h slice.bijection.1)).elim
  · exact (KP.mem_irrefl_d k a (slice.bounded a av)).elim

end YesMetaZFC.SetTheory
