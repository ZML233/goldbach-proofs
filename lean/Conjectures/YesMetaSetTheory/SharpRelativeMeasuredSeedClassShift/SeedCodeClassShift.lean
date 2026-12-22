import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeStageCoherence
import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeLimitSupport
import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeSuccessorLayer
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CofinalOrdinalGraphs

/-! # 用同一原正规测度的参数码得到全 L(X) 初等移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ sharp_seed_index_above_l {ω a : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a) :
    ∃ b : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, M.mem a b.val := by
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oa ow with eq | aw | wa
  · obtain ⟨b, card, wb⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow
    exact ⟨⟨b, card, wb⟩, eq.symm ▸ wb⟩
  · obtain ⟨b, card, wb⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow
    exact ⟨⟨b, card, wb⟩, card.1.transitive ω wb a aw⟩
  · obtain ⟨b, card, ab⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) oa
    exact ⟨⟨b, card, card.1.transitive a ab ω wa⟩, ab⟩

include ZC in
private theoremₛ sharp_seed_index_successor_l {α : M.Domain} (lim : M.IsLimitOrdinal α) :
    ∃ s : (fun X : M.Domain => {x // M.mem x X}) α → (fun X : M.Domain => {x // M.mem x X}) α, (∀ i, M.SuccessorOf (s i).val i.val) ∧
      ∀ i j, M.mem i.val j.val → M.mem (s i).val (s j).val := by
  have existsName (i : (fun X : M.Domain => {x // M.mem x X}) α) : ∃ j : (fun X : M.Domain => {x // M.mem x X}) α, M.SuccessorOf j.val i.val := by
    obtain ⟨j, oj, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (lim.1.mem i.property)
    obtain ⟨k, ka, ik⟩ := lim.2.2 i.val i.property
    have ok := lim.1.mem ka
    have sub : M.MemberSubset j k := fun y hy => ((next y).mp hy).elim
      (fun yi => ok.transitive i.val ik y yi)
      (fun eq => ((ZFC.models_zf_l ZC).1.eq_of_same_members y i.val eq).symm ▸ ik)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oj ok with eq | jk | kj
    · exact ⟨⟨j, eq.symm ▸ ka⟩, next⟩
    · exact ⟨⟨j, lim.1.transitive k ka j jk⟩, next⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) k (sub k kj)).elim
  let s (i : (fun X : M.Domain => {x // M.mem x X}) α) := Classical.choose (existsName i)
  have next (i : (fun X : M.Domain => {x // M.mem x X}) α) := Classical.choose_spec (existsName i)
  refine ⟨s, next, ?_⟩
  intro i j ij
  have oj := lim.1.mem j.property
  have sub : M.MemberSubset (s i).val j.val := fun y hy => ((next i y).mp hy).elim
    (fun yi => oj.transitive i.val ij y yi)
    (fun eq => ((ZFC.models_zf_l ZC).1.eq_of_same_members y i.val eq).symm ▸ ij)
  exact ordinal_down_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (lim.1.mem (s i).property) (lim.1.mem (s j).property)
    sub (next j).predecessor_mem

include ZC in
private theoremₛ sharp_seed_index_later_limit_l {ω α : M.Domain} (hw : M.IsOmega ω)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) (i : (fun X : M.Domain => {x // M.mem x X}) α) :
    ∃ j : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val j.val ∧ M.IsLimitOrdinal j.val := by
  have oa := card.1.1
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  obtain ⟨ν, να, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 i.property i.property
  obtain ⟨j, sum, _⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i.val ow
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oa.mem i.property)).limit_value
    (hw.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) sum
  obtain ⟨zero, empty, zw⟩ := hw.1.1
  have ij := (ZF.ordinalAddition_mem_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow sum).mpr
    (Or.inr ⟨zero, zw, (ZF.ordinalAddition_zero_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty).mpr rfl⟩)
  have jν := ZF.oa_omega_size_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw inf iν sum
  have deny := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 να
  have ja : M.mem j α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) lim.1 oa with eq | lt | gt
    · exact (deny (eq ▸ jν)).elim
    · exact lt
    · obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (lim.1.transitive α gt)
      obtain ⟨g, hg⟩ := jν
      exact (deny (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hf hg)).elim
  exact ⟨⟨j, ja⟩, ij, lim⟩

/-- 同一原参数码在所有不可数基数长度的项商中实现。正规测度提供严格较早的
    项支撑，故实际后继图在共同序数上相容，并在全 L(X) 上给出同一个自嵌入。 -/
theoremₛ sharp_seed_measured_code_full_shift_l
    {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G Qf W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J G)
    (shape : ∀ p U v, Rd_entry_d p U G → M.mem v U →
      ∃ j f n q, M.mem j J ∧ Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j f n p ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q n v)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : Relative.Ja_value_d seedSet κ X)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} (sourceZF : (rt_model_l X nx).Models ZF)
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : Nm_measure_d κ V) (hH : M.mem H V) :
    let N := la_model_l seedSet (ZF.models_kpi_l (ZFC.models_zf_l ZC))
    ∃ Δ, (∀ a, M.mem a Δ ↔ M.mem a J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω G a) ∧
      (∀ p U, Rd_entry_d p U G → Sharp_seed_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ p U) ∧
      ∃ stages : ∀ i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, SharpSeedCodeStage_m (ZFC.models_zf_l ZC) ω B T Δ seedSet i.val,
      ∃ j : N.Domain → N.Domain, Pe_d j ∧
        (∀ x y : N.Domain, j x = y ↔ ∃ i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, Rd_entry_d x.val y.val (stages i).graph) ∧
        (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
        ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  dsimp only
  have cap : M.MemberSubset H κ := measure.ultra.1.1 H hH
  have κX : M.MemberSubset κ X := fun x hx => ((sourceHeight x).mp hx).1
  have HX : M.MemberSubset H X := fun x hx => κX x (cap x hx)
  have unbounded := nm_large_unbounded_l (ZFC.models_zf_l ZC) ord measure.ultra measure.nonprincipal measure.complete hH
  have cofinal : M.IsCofinalSubset H κ := by
    have inhabited : ∃ a, M.mem a κ := by
      obtain ⟨a, ha⟩ := measure.ultra.2.1 H hH
      exact ⟨a, cap a ha⟩
    exact ⟨⟨ord, inhabited, fun a ha =>
      (unbounded a ha).imp fun b hb => ⟨cap b hb.1, hb.2⟩⟩, cap,
      fun a => ⟨unbounded a, fun ⟨b, hb, ab⟩ => ord.transitive b (cap b hb) a ab⟩⟩
  have cover : M.MemberSubset ω θ := card.1.transitive ω above
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  obtain_dep ⟨Δ, bits, bp, ind⟩ :=
    sharp_seed_blueprint_of_code_graph_l (ZFC.models_zf_l ZC) hw family graph read cover en inc
  have code p U (entry : Rd_entry_d p U G) : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ p U :=
    sharp_seed_recovered_code_l (ZFC.models_zf_l ZC) family power graph bits entry (fun v hv => shape p U v entry hv)
  have makeStage (i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω) : Nonempty (SharpSeedCodeStage_m (ZFC.models_zf_l ZC) ω B T Δ seedSet i.val) := by
    let α := i.val
    have oa := i.property.1.1
    have wα : M.MemberSubset ω α := oa.transitive ω i.property.2
    have lim : M.IsLimitOrdinal α := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw)
      ⟨i.property.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) wα⟩
    obtain ⟨next, nextSpec, grows⟩ := sharp_seed_index_successor_l ZC lim
    obtain_dep ⟨Δ', U, δ, g, eGen, HGen, bits', _, layer, _, _, _, covers, moved,
      qM, nu, k, j, ki, ks, ke, je, action, _, graphRead, _, generatorOrdinal, generatorIncreasing,
      generatorCofinal, _⟩ :=
      sharp_seed_code_successor_layer_l ZC hw standard wf card above ord oa ⟨⟨ω, i.property.2⟩⟩
        en inc src tr weak BX κX HX cap family power graph read shape witness sourceHeight sourceLayer sourceZF
        transSeed seed next nextSpec grows
    have same : Δ' = Δ := (ZFC.models_zf_l ZC).1.eq_of_same_members Δ' Δ (fun a => (bits' a).trans (bits a).symm)
    subst Δ'
    let N := rt_model_l U nu
    let inv (x : N.Domain) := Classical.choose (ks x)
    let shift (q : qM.model.Domain) := inv (j (k q))
    have shiftRead (q : qM.model.Domain) : k (shift q) = j (k q) := Classical.choose_spec (ks (j (k q)))
    have shiftAction (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T) :
        shift (qM.term t) = qM.term (bl_rename_m (ZFC.models_zf_l ZC) next t) := ki ((shiftRead _).trans (action t))
    have elem : Pe_d shift := by
      intro n φ closed ρ
      have agree : (image_env_l j (image_env_l k ρ)).bound =
          (image_env_l k (image_env_l shift ρ)).bound := funext fun i => (shiftRead (ρ.bound i)).symm
      exact (ke φ closed ρ).trans ((je φ closed (image_env_l k ρ)).trans
        ((Formula.closed_env_l φ closed agree).trans (ke φ closed (image_env_l shift ρ)).symm))
    have member (x y : qM.model.Domain) : qM.model.mem x y ↔ M.mem (k x).val (k y).val := by
      let ρ : Env qM.model 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
      let φ : Formula 1 2 := .mem .newest (.bound 1)
      have closed : φ.FreeClosed := ⟨rfl, rfl⟩
      exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
        ((ke φ closed ρ).trans (Formula.satisfies_mem_iff (image_env_l k ρ) .newest (.bound 1)))
    let base : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T := .gen (.inl ⟨seedSet, seed seedSet (Or.inl rfl)⟩)
    refine ⟨{
      indexOrdinal := oa
      laterLimit := sharp_seed_index_later_limit_l ZC hw i.property
      U := U
      height := δ
      graph := g
      layer := layer
      covers := covers
      moved := moved
      quotient := qM
      nonempty := nu
      collapse := k
      onto := ks
      member := member
      next := next
      nextSpec := nextSpec
      shift := shift
      elementary := elem
      action := shiftAction
      graphRead := fun q => (graphRead (k q) (k (shift q))).mpr (shiftRead q).symm
      generatorOrdinal := generatorOrdinal
      generatorIncreasing := generatorIncreasing
      generatorCofinal := fun a ai ao => generatorCofinal cofinal a ((layer.cut a).mpr ⟨ai, ao⟩)
      shorten := sharp_seed_named_limit_support_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family
        bp cover en inc witness base measure hH qM
    }⟩
  let stages (i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω) := Classical.choice (makeStage i)
  have agreeOnPrefix (i j : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω) (sub : M.MemberSubset i.val j.val) :
      ∀ a x y, M.IsOrdinal a → Rd_entry_d a x (stages i).graph → Rd_entry_d a y (stages j).graph → x = y := by
    let base (a : M.Domain) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B a T := .gen (.inl ⟨seedSet, seed seedSet (Or.inl rfl)⟩)
    obtain ⟨f, _, fe, rename⟩ := bl_stretch_elementary_l (ZFC.models_zf_l ZC) src tr weak BX hw i.property.1.1
      j.property.1.1 ord κX HX cap ind family bp cover en inc witness (base i.val) (base j.val)
      (stages i).quotient (stages j).quotient (fun k => ⟨k.val, sub k.val k.property⟩) (fun _ _ h => h)
    exact sharp_seed_code_stage_prefix_ordinal_l (ZFC.models_zf_l ZC) wf (stages i) (stages j) sub f fe rename
  have agree (i j : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω) a x y (oa : M.IsOrdinal a)
      (ax : Rd_entry_d a x (stages i).graph) (ay : Rd_entry_d a y (stages j).graph) : x = y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) i.property.1.1 j.property.1.1 with eq | lt | gt
    · have sub : M.MemberSubset i.val j.val := fun a ha => eq ▸ ha
      exact agreeOnPrefix i j sub a x y oa ax ay
    · exact agreeOnPrefix i j (j.property.1.1.transitive i.val lt) a x y oa ax ay
    · exact (agreeOnPrefix j i (i.property.1.1.transitive j.val gt) a y x oa ay ax).symm
  have domainCofinal (a : M.Domain) (oa : M.IsOrdinal a) : ∃ i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, M.mem a (stages i).U := by
    obtain ⟨i, ai⟩ := sharp_seed_index_above_l ZC hw oa
    exact ⟨i, (stages i).covers a ai⟩
  obtain ⟨i, _⟩ := sharp_seed_index_above_l ZC hw (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))
  obtain ⟨a, b, oa, ab, moved⟩ := (stages i).moved
  refine ⟨Δ, bits, code, stages, ?_⟩
  exact sharp_lx_class_shift_of_ordinal_graphs_l (ZFC.models_zf_l ZC) hw transSeed
    (fun i => (stages i).U) (fun i => (stages i).U) (fun i => (stages i).height) (fun i => (stages i).graph)
    (fun i => (stages i).layer) agree domainCofinal ⟨i, a, b, oa, ab, moved⟩

end YesMetaZFC.SetTheory.InnerModel
