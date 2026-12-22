import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.EMLimitSupport
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.GeneratorGraph
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorOrder
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.PureFormulaMeasurableHeight

/-! # EM 坍塌的内部正规生成元枚举 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ sharp_em_limit_finite_bound_l {α δ : M.Domain}
    (limit : M.IsLimitOrdinal δ) (sub : M.MemberSubset δ α) (L : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α))
    (inside : ∀ i ∈ L, M.mem i.val δ) :
    ∃ j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.mem j.val δ ∧ ∀ i ∈ L, M.mem i.val j.val := by
  obtain ⟨j, hj, above⟩ := sharp_finite_upper_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (fun _ hj => limit.1.mem hj)
    limit.2.1 limit.2.2 (fun i : Fin L.length => (L.get i).val)
    (fun i => inside (L.get i) (List.get_mem L i))
  refine ⟨⟨j, sub j hj⟩, hj, ?_⟩
  intro i hi
  obtain ⟨k, rfl⟩ := List.get_of_mem hi
  exact above k

section Source
variable {ω B α T Δ c X R C S D K H θ E κ J Cf Q Sf P Tf Af Ff U : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (trX : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K) (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
  (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q Sf P Tf J Af Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (cover : M.MemberSubset ω θ)
  (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
variable (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ))
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)

include src trX weak BX HX hw oa ord κX cap ind family bp cover en inc in
/-- The original term graph yields a normal generator enumeration. Cofinality in the
    source bounds later generator values, and regression gives continuity at limits. -/
theoremₛ sharp_em_generator_enumeration_l
    {B₀ A W F o p g : M.Domain}
    (infinite : M.MemberSubset ω α)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
    (height : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (cofinal : M.IsCofinalSubset H κ)
    (trU : M.TransitiveSet U) (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (alphabet : Ep_alphabet_d α B₀ A o p) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W)
    (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W) (values : Fn0_d F U g)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w s →
      Rd_entry_d a ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) s) g)
    (shorten : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α), M.IsLimitOrdinal i.val → ∀ t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T),
      qM.model.mem (qM.term t) (qM.term ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i)) →
        ∃ s : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i.val s ∧ qM.term s = qM.term t) :
    ∃ Enum Range, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum α Range ∧ M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum α ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Range Enum ∧ M.MemberSubset Range U ∧
      (∀ i x, Rd_entry_d i x Enum ↔ ∃ hi : M.mem i α, (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) ⟨i, hi⟩) = x) ∧
      (M.IsLimitOrdinal α → ∃ δ, M.IsCofinalSubset Range δ ∧
        ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x) := by
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) := (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) ⟨zero, infinite zero (num_mem_l (ZFC.models_zf_l ZC).1 hw nz)⟩
  obtain_dep ⟨Enum, Range, fn, range, sub, rows⟩ := sharp_em_generator_graph_l (ZFC.models_zf_l ZC) hw weak
    ((base B).mpr (Or.inr rfl)) alphabet words terms values qM j read
  have ordered := sharp_em_generators_increasing_l (ZFC.models_zf_l ZC) src trX weak BX HX hw oa ord
    κX cap ind family bp cover en inc witness seed qM j mem trU onto
  have rowAt (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (x : M.Domain) (ix : Rd_entry_d i.val x Enum) : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i) = x := by
    obtain ⟨_, eq⟩ := (rows i.val x).mp ix
    exact eq
  have row (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : Rd_entry_d i.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i)) Enum :=
    (rows i.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i))).mpr ⟨i.property, rfl⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum α := by
    refine ⟨⟨⟨oa, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
    · intro i hi x ix
      exact rowAt ⟨i, hi⟩ x ix ▸ ordered.1 ⟨i, hi⟩
    · intro i hi k hk ik x y ix ky
      exact rowAt ⟨i, hi⟩ x ix ▸ rowAt ⟨k, hk⟩ y ky ▸ ordered.2 ⟨i, hi⟩ ⟨k, hk⟩ ik
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum := by
    intro i k x ix kx
    have hi := fn.input_mem_of_pairMember ix
    have hk := fn.input_mem_of_pairMember kx
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem hi) (oa.mem hk) with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) x (increasing.2 i hi k hk lt x x ix kx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) x (increasing.2 k hk i hi gt x x kx ix)).elim
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum α Range := ⟨⟨fn, inj⟩, fun x hx =>
    (range x).mp hx |>.imp fun i ix => ⟨fn.input_mem_of_pairMember ix, ix⟩⟩
  have repr (x : M.Domain) (hx : M.mem x U) : ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T), (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) t = x := by
    obtain ⟨r, hr⟩ := onto (⟨x, hx⟩ : (rt_model_l U nu).Domain)
    obtain ⟨t, rfl⟩ := qM.onto r
    exact ⟨t, congrArg Subtype.val hr⟩
  have bounded (t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T)) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (later : ∀ a ∈ t.ord_support, M.mem a.val i.val)
      (ot : M.IsOrdinal ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) t)) : M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) t) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i)) :=
    sharp_em_term_below_later_generator_l (ZFC.models_zf_l ZC) src trX weak BX HX hw oa ord
      κX cap ind family bp cover en inc witness seed qM j mem trU onto height cofinal t i later ot
  have normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum α := by
    refine ⟨increasing, increasing.1, ?_⟩
    intro i hi x hx
    obtain ⟨limit, ix⟩ := hx
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨i, hi⟩
    have kx := rowAt k x ix
    obtain ⟨r, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Enum i
    have restricted : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r i Range :=
      cut.isSetFunctionFromTo fn (oa.transitive i hi)
    obtain ⟨L, rangeL⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) restricted.1 restricted.2.1
    refine ⟨r, L, cut, rangeL, fun z => ⟨?_, ?_⟩⟩
    · intro zx
      have xU : M.mem x U := sub x (fn.output_mem_of_pairMember ix)
      obtain ⟨t, tx⟩ := repr z (trU x xU z zx)
      have below : qM.model.mem (qM.term t) (qM.term ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) k)) := (mem _ _).mpr
        (show M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) t) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) k)) from tx.symm ▸ kx.symm ▸ zx)
      obtain_dep ⟨s, earlier, same⟩ := shorten k limit t below
      have sx : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) s = z := (congrArg (fun y => (j y).val) same).trans tx
      obtain ⟨a, ai, later⟩ := sharp_em_limit_finite_bound_l ZC limit (oa.transitive i hi) s.ord_support earlier
      have oz := (increasing.1.2 i hi x ix).mem zx
      have sz := bounded s a later (sx.symm ▸ oz)
      have hit := (cut.2 a.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) a))).mpr ⟨ai, row a⟩
      exact ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) a), (rangeL _).mpr ⟨a.val, hit⟩, sx ▸ sz⟩
    · rintro ⟨y, yL, zy⟩
      obtain ⟨a, ay⟩ := (rangeL y).mp yL
      obtain ⟨ai, ay⟩ := (cut.2 a y).mp ay
      have ax := increasing.2 a (fn.input_mem_of_pairMember ay) i hi ai y x ay ix
      exact (increasing.1.2 i hi x ix).transitive y ax z zy
  refine ⟨Enum, Range, bij, normal, range, sub, rows, ?_⟩
  intro lim
  obtainₛ δ, union := ⟪⋃Range⟫
  have ordH (x : M.Domain) (hx : M.mem x Range) : M.IsOrdinal x := by
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact increasing.1.2 i (fn.input_mem_of_pairMember ix) x ix
  have ordδ := Structure.IsOrdinal.of_union (ZF.modelsKP (ZFC.models_zf_l ZC)) union ordH
  have Hδ : M.MemberSubset Range δ := by
    intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    have hi := fn.input_mem_of_pairMember ix
    obtain ⟨a, ha, ia⟩ := lim.2.2 i hi
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨a, ha⟩
    exact (union x).mpr ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) k), (range _).mpr ⟨a, row k⟩,
      increasing.2 i hi a ha ia x _ ix (row k)⟩
  have limδ : M.IsLimitOrdinal δ := by
    refine ⟨ordδ, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := lim.2.1
      let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨i, hi⟩
      exact ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) k), Hδ _ ((range _).mpr ⟨i, row k⟩)⟩
    · intro x hx
      obtain ⟨y, hy, xy⟩ := (union x).mp hx
      exact ⟨y, Hδ y hy, xy⟩
  refine ⟨δ, ⟨limδ, Hδ, union⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨y, hy, xy⟩ := (union x).mp hx
    exact ⟨trU y (sub y hy) x xy, (ordH y hy).mem xy⟩
  · rintro ⟨hx, ox⟩
    obtain ⟨s, sx⟩ := repr x hx
    obtain ⟨i, _, later⟩ := sharp_em_limit_finite_bound_l ZC lim (fun _ h => h)
      s.ord_support (fun a _ => a.property)
    exact (union x).mpr ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T))) i), (range _).mpr ⟨i.val, row i⟩,
      sx ▸ bounded s i later (sx.symm ▸ ox)⟩


end Source

section Measured
variable {ω κ α : M.Domain} (source : Sharp_measurable_source_m ZC ω κ)
variable {U : M.Domain} (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T source.Δ))
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)

/-- 同一个坍塌的生成元图读取全部坐标，并实际产生极限支撑证书。
    在极限长度处，值域的并精确读取目标载体的全部序数。 -/
theoremₛ Sharp_measurable_source_m.generator_enumeration_l
    {B₀ A W F o p g : M.Domain} (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x)
    (trU : M.TransitiveSet U) (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (base : ∀ x, M.mem x B₀ ↔ M.mem x source.B ∨ x = source.B)
    (alphabet : Ep_alphabet_d α B₀ A o p) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W)
    (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F source.T W) (values : Fn0_d F U g)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w s →
      Rd_entry_d a ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) s) g) :
    ∃ E H, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H ∧ M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H E ∧ M.MemberSubset H U ∧
      (∀ i x, Rd_entry_d i x E ↔ ∃ hi : M.mem i α, (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) ⟨i, hi⟩) = x) ∧
      Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E ∧
      (M.IsLimitOrdinal α → ∃ δ, M.IsCofinalSubset H δ ∧
        ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x) := by
  obtain_dep ⟨C, S, D, K, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, S₀, P, Tf, Af, Ff, family⟩ := source.family
  have hw := source.omega
  have ord := source.cardinal.1
  have cap := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have cover := ord.transitive ω source.above
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  have shorten := sharp_em_limit_support_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord
    cap source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
    source.empty source.measure source.large qM
  obtain_dep ⟨E, H, bij, normal, range, sub, rows, exactHeight⟩ :=
    sharp_em_generator_enumeration_l ZC source.src trX weak BX HX hw oa ord source.ordinals cap
      source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing qM j
      infinite witness height (Sharp_measurable_source_m.cofinal_l ZC source) trU onto mem
      base alphabet words terms values read shorten
  have rowAt (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (x : M.Domain) (ix : Rd_entry_d i.val x E) : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i) = x := by
    obtain ⟨_, eq⟩ := (rows i.val x).mp ix
    exact eq
  have prefixCover : Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E :=
    sharp_em_prefix_cover_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord cap
      source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
      source.empty source.measure source.large qM j onto mem trU base alphabet words terms values read rowAt
  exact ⟨E, H, bij, normal, range, sub, rows, prefixCover, exactHeight⟩

end Measured
end YesMetaZFC.SetTheory.InnerModel
