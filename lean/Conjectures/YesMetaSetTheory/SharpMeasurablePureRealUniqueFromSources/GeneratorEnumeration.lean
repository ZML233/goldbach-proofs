import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.EMLimitSupport
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.GeneratorGraph
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.GeneratorOrder
import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurableHeight

/-! # 同一测度 EM 坍塌的内部正规生成元枚举 -/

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
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) := (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) ⟨zero, infinite zero (num_mem_l (ZFC.models_zf_l ZC).1 hw nz)⟩
  obtain_dep ⟨E, H, fn, range, sub, rows⟩ := sharp_em_generator_graph_l (ZFC.models_zf_l ZC) hw weak
    ((base source.B).mpr (Or.inr rfl)) alphabet words terms values qM j read
  have ordered := sharp_em_generators_increasing_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord
    source.ordinals cap source.indiscernible family source.blueprint cover source.enumeration.1.1
    source.increasing witness seed qM j mem trU onto
  have rowAt (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (x : M.Domain) (ix : Rd_entry_d i.val x E) : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i) = x := by
    obtain ⟨_, eq⟩ := (rows i.val x).mp ix
    exact eq
  have row (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : Rd_entry_d i.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i)) E :=
    (rows i.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i))).mpr ⟨i.property, rfl⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α := by
    refine ⟨⟨⟨oa, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
    · intro i hi x ix
      exact rowAt ⟨i, hi⟩ x ix ▸ ordered.1 ⟨i, hi⟩
    · intro i hi k hk ik x y ix ky
      exact rowAt ⟨i, hi⟩ x ix ▸ rowAt ⟨k, hk⟩ y ky ▸ ordered.2 ⟨i, hi⟩ ⟨k, hk⟩ ik
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E := by
    intro i k x ix kx
    have hi := fn.input_mem_of_pairMember ix
    have hk := fn.input_mem_of_pairMember kx
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem hi) (oa.mem hk) with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) x (increasing.2 i hi k hk lt x x ix kx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) x (increasing.2 k hk i hi gt x x kx ix)).elim
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H := ⟨⟨fn, inj⟩, fun x hx =>
    (range x).mp hx |>.imp fun i ix => ⟨fn.input_mem_of_pairMember ix, ix⟩⟩
  have prefixCover : Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E :=
    sharp_em_prefix_cover_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord cap
      source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
      source.empty source.measure source.large qM j onto mem trU base alphabet words terms values read rowAt
  have repr (x : M.Domain) (hx : M.mem x U) : ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T), (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t = x := by
    obtain ⟨r, hr⟩ := onto (⟨x, hx⟩ : (rt_model_l U nu).Domain)
    obtain ⟨t, rfl⟩ := qM.onto r
    exact ⟨t, congrArg Subtype.val hr⟩
  have bounded (t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T)) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (later : ∀ a ∈ t.ord_support, M.mem a.val i.val)
      (ot : M.IsOrdinal ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t)) : M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i)) :=
    sharp_em_term_below_later_generator_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord
      source.ordinals cap source.indiscernible family source.blueprint cover source.enumeration.1.1
      source.increasing witness seed qM j mem trU onto height
      (Sharp_measurable_source_m.cofinal_l ZC source) t i later ot
  have normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α := by
    refine ⟨increasing, increasing.1, ?_⟩
    intro i hi x hx
    obtain ⟨limit, ix⟩ := hx
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨i, hi⟩
    have kx := rowAt k x ix
    obtain ⟨r, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E i
    have restricted : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r i H :=
      cut.isSetFunctionFromTo fn (oa.transitive i hi)
    obtain ⟨L, rangeL⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) restricted.1 restricted.2.1
    refine ⟨r, L, cut, rangeL, fun z => ⟨?_, ?_⟩⟩
    · intro zx
      have xU : M.mem x U := sub x (fn.output_mem_of_pairMember ix)
      obtain ⟨t, tx⟩ := repr z (trU x xU z zx)
      have below : qM.model.mem (qM.term t) (qM.term ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) k)) := (mem _ _).mpr
        (show M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) k)) from tx.symm ▸ kx.symm ▸ zx)
      obtain_dep ⟨s, earlier, same⟩ := sharp_em_limit_support_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord
        cap source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
        source.empty source.measure source.large qM k limit t below
      have sx : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) s = z := (congrArg (fun y => (j y).val) same).trans tx
      obtain ⟨a, ai, later⟩ := sharp_em_limit_finite_bound_l ZC limit (oa.transitive i hi) s.ord_support earlier
      have oz := (increasing.1.2 i hi x ix).mem zx
      have sz := bounded s a later (sx.symm ▸ oz)
      have hit := (cut.2 a.val ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) a))).mpr ⟨ai, row a⟩
      exact ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) a), (rangeL _).mpr ⟨a.val, hit⟩, sx ▸ sz⟩
    · rintro ⟨y, yL, zy⟩
      obtain ⟨a, ay⟩ := (rangeL y).mp yL
      obtain ⟨ai, ay⟩ := (cut.2 a y).mp ay
      have ax := increasing.2 a (fn.input_mem_of_pairMember ay) i hi ai y x ay ix
      exact (increasing.1.2 i hi x ix).transitive y ax z zy
  refine ⟨E, H, bij, normal, range, sub, rows, prefixCover, ?_⟩
  intro lim
  obtainₛ δ, union := ⟪⋃H⟫
  have ordH (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact increasing.1.2 i (fn.input_mem_of_pairMember ix) x ix
  have ordδ := Structure.IsOrdinal.of_union (ZF.modelsKP (ZFC.models_zf_l ZC)) union ordH
  have Hδ : M.MemberSubset H δ := by
    intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    have hi := fn.input_mem_of_pairMember ix
    obtain ⟨a, ha, ia⟩ := lim.2.2 i hi
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨a, ha⟩
    exact (union x).mpr ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) k), (range _).mpr ⟨a, row k⟩,
      increasing.2 i hi a ha ia x _ ix (row k)⟩
  have limδ : M.IsLimitOrdinal δ := by
    refine ⟨ordδ, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := lim.2.1
      let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨i, hi⟩
      exact ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) k), Hδ _ ((range _).mpr ⟨i, row k⟩)⟩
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
    exact (union x).mpr ⟨(fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) i), (range _).mpr ⟨i.val, row i⟩,
      sx ▸ bounded s i later (sx.symm ▸ ox)⟩

end Measured
end YesMetaZFC.SetTheory.InnerModel
