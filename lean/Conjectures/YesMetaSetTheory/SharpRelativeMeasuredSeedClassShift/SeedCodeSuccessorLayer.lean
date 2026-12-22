import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeLayerRecognition
import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeLongRealization
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorGraph
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorOrder
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.InternalSuccessorGraph
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 相对原码的精确层和内在后继图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 原码、赋值、项商和实际取值边所决定的后继移位。保留原坍塌和逐项作用，
    得到同一种子的 Jensen 层图、生成元图和用于长程比较的序数界。 -/
theoremₛ sharp_seed_code_successor_layer_l
    {ω θ κ α B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α) (nonempty : Nonempty ((fun X : M.Domain => {x // M.mem x X}) α))
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D L)
    (BX : M.MemberSubset B X) (κX : M.MemberSubset κ X) (HX : M.MemberSubset H X)
    (cap : M.MemberSubset H κ)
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
    (h : (fun X : M.Domain => {x // M.mem x X}) α → (fun X : M.Domain => {x // M.mem x X}) α) (next : ∀ i, M.SuccessorOf (h i).val i.val)
    (grows : ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val) :
    ∃ Δ U δ gShift eGen HGen,
      (∀ a, M.mem a Δ ↔ M.mem a J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω G a) ∧
      (∀ p V, Rd_entry_d p V G → Sharp_seed_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ p V) ∧
      SharpSeedLayerMap_d (ZFC.models_zf_l ZC) seedSet U U δ gShift ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) eGen α HGen ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) HGen eGen ∧ M.MemberSubset HGen U ∧
      M.MemberSubset α U ∧
      (∃ a b, M.IsOrdinal a ∧ Rd_entry_d a b gShift ∧ b ≠ a) ∧
      ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ),
      ∃ nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U),
      ∃ k : qM.model.Domain → (rt_model_l U nu).Domain,
      ∃ j : (rt_model_l U nu).Domain → (rt_model_l U nu).Domain,
        Function.Injective k ∧ Function.Surjective k ∧ Pe_d k ∧ Pe_d j ∧
        (∀ t, j (k (qM.term t)) = k (qM.term (bl_rename_m (ZFC.models_zf_l ZC) h t))) ∧
        (∀ x, ∀ hx : x = seedSet ∨ M.mem x seedSet,
          (k (qM.term (.gen (.inl ⟨x, seed x hx⟩)))).val = x) ∧
        (∀ x y : (rt_model_l U nu).Domain, Rd_entry_d x.val y.val gShift ↔ j x = y) ∧
        (∀ i x, Rd_entry_d i x eGen ↔
          ∃ hi : M.mem i α, (k (qM.term (.gen (.inr ⟨i, hi⟩)))).val = x) ∧
        (∀ i : (fun X : M.Domain => {x // M.mem x X}) α, M.IsOrdinal (k (qM.term (.gen (.inr i)))).val) ∧
        (∀ i t : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val t.val →
          M.mem (k (qM.term (.gen (.inr i)))).val (k (qM.term (.gen (.inr t)))).val) ∧
        (M.IsCofinalSubset H κ →
          ∀ a, M.mem a δ → ∃ i : (fun X : M.Domain => {x // M.mem x X}) α, M.mem a (k (qM.term (.gen (.inr i)))).val) ∧
        ∃ o p B₀ A₀ words F eqs classes rel q f g,
          (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
          Ep_alphabet_d α B₀ A₀ o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A₀ words ∧
          M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T words ∧ Qt_map_d F eqs q classes ∧
          Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
          (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
          ∀ a l w s, M.mem a F → KPair_d M a l w →
            Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T L H o p l w s →
            Rd_entry_d a (k (qM.term s)).val g := by
  obtain_dep ⟨Δ, U, bits, code, trU, qM, nu, k, j, ki, ks, ke, je, action, literal,
    fixedNames, _, _, moved, o, p, B₀, A₀, words, F, eqs, classes, rel, q, f, g,
    actualBase, alphabet, seqs, terms, quotient, iso, values, edge, rows⟩ :=
    sharp_seed_code_long_realization_l ZC hw wf card above ord oa en inc src tr weak BX κX HX cap
      family power graph read shape witness transSeed seed h grows
  have cover : M.MemberSubset ω θ := card.1.transitive ω above
  have seedB : M.mem seedSet B := seed seedSet (Or.inl rfl)
  obtain ⟨zU, δ, oδ, cut, layer⟩ :=
    sharp_seed_code_collapse_recognition_l (ZFC.models_zf_l ZC) hw ord oa cover en inc src tr weak BX κX HX cap
      family graph read bits witness sourceHeight sourceLayer sourceZF seedB trU qM k ke ks
      (literal seedSet (Or.inl rfl))
  let N := rt_model_l U nu
  let inv (x : N.Domain) := Classical.choose (ks x)
  have invRead (x : N.Domain) : k (inv x) = x := Classical.choose_spec (ks x)
  let shift (x : qM.model.Domain) := inv (j (k x))
  have shiftRead (x : qM.model.Domain) : k (shift x) = j (k x) := invRead _
  have shiftTerm (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T) :
      shift (qM.term t) = qM.term (bl_rename_m (ZFC.models_zf_l ZC) h t) :=
    ki ((shiftRead _).trans (action t))
  obtain ⟨gShift, gf, shiftRows⟩ := sharp_em_internal_successor_graph_l (ZFC.models_zf_l ZC)
    hw standard src tr weak BX HX actualBase alphabet seqs terms qM k h next shift shiftTerm rows
    oa ki ks values
  have shiftEdge (x : N.Domain) : Rd_entry_d x.val (j x).val gShift := by
    obtain ⟨r, rfl⟩ := ks x
    simpa only [shiftRead] using shiftRows r
  have shiftGraph (x y : N.Domain) : Rd_entry_d x.val y.val gShift ↔ j x = y :=
    ⟨fun xy => Subtype.ext (gf.1.2 x.val _ _ (shiftEdge x) xy),
      fun xy => xy ▸ shiftEdge x⟩
  have fixed (x : M.Domain) (hx : x = seedSet ∨ M.mem x seedSet) :
      Rd_entry_d x x gShift := by
    let b : (fun X : M.Domain => {x // M.mem x X}) B := ⟨x, seed x hx⟩
    have e := shiftEdge (k (qM.term (.gen (.inl b))))
    rw [fixedNames b] at e
    have vb : (k (qM.term (.gen (.inl b)))).val = x := literal x hx
    simpa only [vb] using e
  have stage : SharpSeedLayerMap_d (ZFC.models_zf_l ZC) seedSet U U δ gShift := by
    refine ⟨trU, trU, nu, nu, zU, zU, gf, ?_, fixed seedSet (Or.inl rfl),
      fun x hx => fixed x (Or.inr hx), oδ, cut, layer⟩
    intro n φ closed ρ τ hits
    exact (je φ closed ρ).trans (Formula.closed_env_l φ closed
      (funext fun i => (shiftGraph (ρ.bound i) (τ.bound i)).mp (hits i)))
  obtain ⟨eGen, HGen, genFn, genRange, genSub, genRead⟩ :=
    sharp_em_generator_graph_l (ZFC.models_zf_l ZC) hw weak ((actualBase B).mpr (Or.inr rfl)) alphabet
      seqs terms values qM k
      (fun a l w s ha pair word =>
        rows a l w s ha pair (word.row_read_l (ZFC.models_zf_l ZC) hw alphabet.distinct src tr weak BX HX))
  obtain_dep ⟨Δ', bits', bp, ind⟩ :=
    sharp_seed_blueprint_of_code_graph_l (ZFC.models_zf_l ZC) hw family graph read cover en inc
  have same : Δ' = Δ :=
    (ZFC.models_zf_l ZC).1.eq_of_same_members Δ' Δ (fun a => (bits' a).trans (bits a).symm)
  subst Δ'
  let base : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T := .gen (.inl ⟨seedSet, seedB⟩)
  let gen (i : (fun X : M.Domain => {x // M.mem x X}) α) := k (qM.term (.gen (.inr i)))
  have kmem (x y : qM.model.Domain) : qM.model.mem x y ↔ N.mem (k x) (k y) := by
    let ρ : Env qM.model 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
      ((ke φ ⟨rfl, rfl⟩ ρ).trans (Formula.satisfies_mem_iff (image_env_l k ρ) .newest (.bound 1)))
  obtain ⟨ordGen, incGen⟩ :=
    sharp_em_generators_increasing_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family bp cover en inc
      witness base qM k kmem trU ks
  have incGraph a b x y (ab : M.mem a b) (ax : Rd_entry_d a x eGen) (by₀ : Rd_entry_d b y eGen) :
      M.mem x y := by
    obtain ⟨ha, rfl⟩ := (genRead a x).mp ax
    obtain ⟨hb, rfl⟩ := (genRead b y).mp by₀
    exact incGen ⟨a, ha⟩ ⟨b, hb⟩ ab
  have covered : M.MemberSubset α U := by
    intro a ha
    let i : (fun X : M.Domain => {x // M.mem x X}) α := ⟨a, ha⟩
    have edge : Rd_entry_d a (gen i).val eGen := (genRead a _).mpr ⟨ha, rfl⟩
    have notBelow := nm_no_drop_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa genFn incGraph a (gen i).val edge
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem ha) (ordGen i) with eq | hi | lo
    · exact eq.symm ▸ (gen i).property
    · exact trU _ (gen i).property _ hi
    · exact (notBelow lo).elim
  have motion : ∃ a b, M.IsOrdinal a ∧ Rd_entry_d a b gShift ∧ b ≠ a := by
    obtain ⟨i⟩ := nonempty
    have lt := moved i (next i).predecessor_mem
    refine ⟨(gen i).val, (j (gen i)).val, ordGen i, shiftEdge (gen i), fun eq => ?_⟩
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) (gen i).val (show M.mem (gen i).val (gen i).val from eq ▸ lt)
  have later (l : List ((fun X : M.Domain => {x // M.mem x X}) α)) : ∃ i : (fun X : M.Domain => {x // M.mem x X}) α, ∀ a ∈ l, M.mem a.val i.val := by
    induction l with
    | nil =>
      obtain ⟨i⟩ := nonempty
      exact ⟨i, by simp⟩
    | cons a l ih =>
      obtain ⟨i, hi⟩ := ih
      have larger (ar : M.mem a.val (h i).val) :
          ∀ b ∈ a :: l, M.mem b.val (h i).val := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | bl
        · exact ar
        · exact (oa.mem (h i).property).transitive i.val (next i).predecessor_mem b.val (hi b bl)
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem a.property) (oa.mem i.property) with eq | ai | ia
      · exact ⟨h i, larger (eq.symm ▸ (next i).predecessor_mem)⟩
      · exact ⟨h i, larger ((oa.mem (h i).property).transitive i.val (next i).predecessor_mem a.val ai)⟩
      · refine ⟨h a, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with eq | bl
        · subst b
          exact (next a).predecessor_mem
        · exact (oa.mem (h a).property).transitive a.val (next a).predecessor_mem b.val
            ((oa.mem a.property).transitive i.val ia b.val (hi b bl))
  have cofinal (hc : M.IsCofinalSubset H κ) (a : M.Domain) (ha : M.mem a δ) :
      ∃ i : (fun X : M.Domain => {x // M.mem x X}) α, M.mem a (gen i).val := by
    obtain ⟨aU, ao⟩ := (cut a).mp ha
    obtain ⟨x, xRead⟩ := ks ⟨a, aU⟩
    obtain ⟨t, rfl⟩ := qM.onto x
    have eq : (k (qM.term t)).val = a := congrArg Subtype.val xRead
    obtain ⟨i, hi⟩ := later t.ord_support
    have termOrdinal : M.IsOrdinal (k (qM.term t)).val := Eq.mpr (congrArg M.IsOrdinal eq) ao
    have bound : M.mem (k (qM.term t)).val (gen i).val :=
      sharp_em_term_below_later_generator_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family
        bp cover en inc witness base qM k kmem trU ks sourceHeight hc t i hi termOrdinal
    exact ⟨i, eq ▸ bound⟩
  exact ⟨Δ, U, δ, gShift, eGen, HGen, bits, code, stage, genFn, genRange, genSub, covered, motion,
    qM, nu, k, j, ki, ks, ke, je, action, literal, shiftGraph, genRead, ordGen, incGen, cofinal,
    o, p, B₀, A₀, words, F, eqs, classes, rel, q, f, g, actualBase, alphabet, seqs, terms, quotient,
    iso, values, edge, rows⟩

end YesMetaZFC.SetTheory.InnerModel
