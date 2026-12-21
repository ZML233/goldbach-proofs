import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # Steel §3.2 中从锐锋移位派生的顶扩张子

在相对 Jensen 源层取实际有限幂，从集合图上的移位派生测度。
坐标逆像由源层的有界分离构造，测度值由同一张图的目标种子读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_embedding_graph_l {ω X P Y Q j}
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
  obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
  exact e.1.1

private theoremₛ momega_seed_space_l {ω A B P Q α β X Y j κ k L n a D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (hn : M.mem n ω)
    (ha : Fn0_d n L a) (space : Ep_space_d κ n D) :
    ∃ D', M.mem D X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) D D' j ∧ M.mem a D' := by
  let K := ZF.modelsKP Z
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun := momega_embedding_graph_l Z emb
  have nκ := crit.ordinal.transitive ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit) n hn
  obtain_dep ⟨D₀, hD₀X, space₀⟩ := ja_finite_space_l Z hw oa source crit.source hn
  have eq : D₀ = D := Z.1.eq_of_same_members D₀ D (fun s =>
    (space₀ s).trans ⟨fun hs => (space s).mpr (fn0_of_function_l K hs),
      fun hs => fn0_function_l K ((space s).mp hs)⟩)
  have hDX : M.mem D X := eq ▸ hD₀X
  obtain_dep ⟨D', _, hjD⟩ := jfun.2.2 D hDX
  obtain_dep ⟨H, hHY, space'⟩ := ja_finite_space_l Z hw ob target
    (jfun.output_mem_of_pairMember crit.image) hn
  have haY := ty H hHY a ((space' a).mpr (fn0_function_l K (ha.mono_target_l bound)))
  exact ⟨D', hDX, hjD, es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty (crit.fixed n nκ)
    crit.image hjD space bound haY ha⟩

private theoremₛ momega_derived_row_l {j κ L S F n a U}
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (ha : Fn0_d n L a) (row : Rd_entry_d a U F) :
    ∃ D, Ep_space_d κ n D ∧ Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j a D U := by
  obtain_dep ⟨_, m, D, hm, space, measure⟩ := (derived.2.2 a U).mp row
  have eq := hm.domain_eq_l Z.1 ha
  subst m
  exact ⟨D, space, measure⟩

/-- 源层的实际有界真值集在同一张 F 的对应行上测度为一，当且仅当像公式在该支撑处成立。 -/
theoremₛ sharp4MOmega_top_measure_delta_l {ω A B P Q α β X Y j κ k L S F n a U}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (row : Rd_entry_d a U F)
    {r} (φ : Delta0UnarySchema r) (ρ η : Env M r)
    (params : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j) :
    ∃ T, M.mem T X ∧ (∀ s, M.mem s T ↔ Fn0_d n κ s ∧ φ.toUnarySchema.denote ρ s) ∧
      (M.mem T U ↔ φ.toUnarySchema.denote η a) := by
  obtain_dep ⟨D, space, measure⟩ := momega_derived_row_l Z derived ha row
  obtain_dep ⟨D', hDX, hjD, haD'⟩ := momega_seed_space_l Z hw oa ob source target emb crit bound hn ha space
  have jfun := momega_embedding_graph_l Z emb
  obtain_dep ⟨T, hTX, truth⟩ := ja_separation_l Z oa source hDX φ ρ
    (fun i => jfun.input_mem_of_pairMember (params i))
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  exact ⟨T, hTX, fun s => (truth s).trans (and_congr (space s) Iff.rfl),
    ed_value_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty hjD haD' measure φ ρ η params hTX truth⟩

private theoremₛ momega_fixed_coordinates_l {ω A P Q α X Y j κ k m n q}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d A α X)
    (ty : M.TransitiveSet Y) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (hm : M.mem m ω) (hn : M.mem n ω)
    (hq : Fn0_d m n q) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q q j := by
  let K := ZF.modelsKP Z
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have jfun := momega_embedding_graph_l Z emb
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit
  have mκ := crit.ordinal.transitive ω ωκ m hm
  have nκ := crit.ordinal.transitive ω ωκ n hn
  have jn := crit.fixed n nκ
  obtain_dep ⟨H, hHX, space⟩ := ja_finite_space_l Z hw oa source
    (jfun.input_mem_of_pairMember jn) hm
  have qX := tx H hHX q ((space q).mpr (fn0_function_l K hq))
  obtain_dep ⟨q', _, jq⟩ := jfun.2.2 q qX
  have hq' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty (crit.fixed m mκ) jn jq).mp hq
  have eq : q = q' := hq.ext_l Z.1 hq' (fun i hi => by
    obtain_dep ⟨v, hv, edge⟩ := hq.2.1 i hi
    have ji := crit.fixed i (crit.ordinal.transitive m mκ i hi)
    have jv := crit.fixed v (crit.ordinal.transitive n nκ v hv)
    exact ⟨v, edge, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty ji jv jq).mp edge⟩)
  exact eq.symm ▸ jq

/-- 坐标重排的逆像是源层中的实际集合，两行对逆像和原集合给出相同判定。 -/
theoremₛ sharp4MOmega_top_measure_reindex_l {ω A B P Q α β X Y j κ k L S F m n q a b U V C}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F)
    (hm : M.mem m ω) (hn : M.mem n ω) (hq : Fn0_d m n q) (ha : Fn0_d n L a)
    (hb : Cp0_d m n L q a b) (rowA : Rd_entry_d a V F) (rowB : Rd_entry_d b U F)
    (hCX : M.mem C X) (small : ∀ t, M.mem t C → Fn0_d m κ t) :
    ∃ T, M.mem T X ∧ Es_pull_d m n κ q C T ∧ (M.mem T V ↔ M.mem C U) := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun := momega_embedding_graph_l Z emb
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit
  have jm := crit.fixed m (crit.ordinal.transitive ω ωκ m hm)
  have jn := crit.fixed n (crit.ordinal.transitive ω ωκ n hn)
  have jq := momega_fixed_coordinates_l Z hw oa source ty emb crit hm hn hq
  obtain_dep ⟨D, space, measure⟩ := momega_derived_row_l Z derived hb.1 rowB
  obtain_dep ⟨C', _, jC⟩ := jfun.2.2 C hCX
  have valueC := ed_filter_member_l (kp_pair_l (ZF.modelsKP Z)) jfun.1 measure (fun t ht => (space t).mpr (small t ht)) jC
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (cp0_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (cp0_delta_l ..) }
  let ρ : Env M 5 := ⟨Fin.cases C (Fin.cases q (Fin.cases κ (Fin.cases n (fun _ => m)))), fun _ => m⟩
  let η : Env M 5 := ⟨Fin.cases C' (Fin.cases q (Fin.cases k (Fin.cases n (fun _ => m)))), fun _ => m⟩
  have read (σ : Env M 5) s : φ.toUnarySchema.denote σ s ↔
      ∃ t, M.mem t (σ.bound 0) ∧ Cp0_d (σ.bound 4) (σ.bound 3) (σ.bound 2) (σ.bound 1) s t := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, cp0_sat_l Z.1] <;> rfl
  obtain_dep ⟨T, hTX, cut, valueT⟩ := sharp4MOmega_top_measure_delta_l Z hw oa ob source target emb crit
    bound derived hn ha rowA φ ρ η (Fin.cases jC (Fin.cases jq (Fin.cases crit.image (Fin.cases jn (fun _ => jm)))))
  have targetValue : φ.toUnarySchema.denote η a ↔ M.mem b C' := by
    refine (read η a).trans ⟨?_, fun ht => ⟨b, ht, cp0_mono_l bound hb⟩⟩
    rintro ⟨t, ht, comp⟩
    have eq := cp0_unique_l Z.1 hq (ha.mono_target_l bound) comp (cp0_mono_l bound hb)
    exact eq ▸ ht
  exact ⟨T, hTX, fun s => (cut s).trans (and_congr_right fun _ => read ρ s),
    (valueT.trans targetValue).trans valueC.symm⟩

/-- 同一张派生图具有全部内部有限支撑，其超滤和协调律均作用于相对 Jensen 源层。 -/
theoremₛ sharp4MOmega_top_extender_l {ω A B P Q α β X Y j κ k L}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) :
    ∃ S F, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧ Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F ∧
      Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F := by
  let K := ZF.modelsKP Z
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw L
  obtain_dep ⟨F, derived⟩ := es_family_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hS j κ
  refine ⟨S, F, hS, derived, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n a hn ha
    have haS := (hS a).mpr ⟨n, hn, fn0_function_l K ha⟩
    exact (derived.2.1 a).mp haS
  · exact fun a U V hU hV => derived.1.2 a U V hU hV
  · intro a U row
    obtain_dep ⟨haS, n, D, ha, space, measure⟩ := (derived.2.2 a U).mp row
    obtain_dep ⟨m, hm, hma⟩ := (hS a).mp haS
    have he := ha.domain_eq_l Z.1 (fn0_of_function_l K hma)
    have hn : M.mem n ω := he.symm ▸ hm
    obtain_dep ⟨D', _, hjD, haD'⟩ := momega_seed_space_l Z hw oa ob source target emb crit bound hn ha space
    obtain_dep ⟨E, V, hE, hv, ultra⟩ := ed_source_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty closed hjD haD'
    have eq := ed_filter_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hv measure
    exact ⟨n, D, hn, ha, space, eq ▸ ultra.source_l hE⟩
  · intro m n q a b U V C hm hn hCX hq ha hb rowA rowB small
    obtain_dep ⟨T, _, pull, value⟩ := sharp4MOmega_top_measure_reindex_l Z hw oa ob source target emb crit
      bound derived hm hn hq ha hb rowA rowB hCX small
    exact ⟨T, pull, value⟩

end YesMetaZFC.SetTheory.InnerModel
