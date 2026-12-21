import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.PureFormulaJensenRecognition
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.PureFormulaIsomorphism
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull

/-! # The cofinal Jensen seed of the given remarkable EM quotient -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
/-- The actual collapse of a coded presentation reads the same values as the collapse
    of its term quotient, including the values used in the original term-value graph. -/
private theoremₛ sharp_standard_collapse_graph_l
    {N : Structure.{u}} {X R U : M.Domain} {nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)}
    (wf : WellFounded M.mem) (ext : Extensional N) (tr : M.TransitiveSet U)
    (repr : N.Domain → (fun X : M.Domain => {x // M.mem x X}) X) (reprOnto : Function.Surjective repr)
    (reprMem : ∀ x y, N.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R)
    (j : N.Domain → (rt_model_l U nu).Domain) (onto : Function.Surjective j)
    (mem : ∀ x y, N.mem x y ↔ M.mem (j x).val (j y).val) :
    ∃ f, Wc_iso_d X R U f ∧ ∀ x, Rd_entry_d (repr x).val (j x).val f := by
  classical
  have well : Wf_rel_d X R := by
    intro A sub nonempty
    have minimum (w : M.Domain) (acc : Acc M.mem w) :
        ∀ x : N.Domain, (j x).val = w → M.mem (repr x).val A →
          ∃ a, M.mem a A ∧ ∀ b, M.mem b A → ¬ Rd_entry_d b a R := by
      induction acc with
      | intro w _ ih =>
        intro x eq hx
        by_cases existsPrev : ∃ a, M.mem a A ∧ Rd_entry_d a (repr x).val R
        · obtain_dep ⟨a, ha, ax⟩ := existsPrev
          obtain ⟨y, hy⟩ := reprOnto ⟨a, sub a ha⟩
          have value : (repr y).val = a := congrArg Subtype.val hy
          have yx : N.mem y x := (reprMem y x).mpr (value.symm ▸ ax)
          exact ih _ (eq ▸ (mem y x).mp yx) y rfl (value.symm ▸ ha)
        · exact ⟨(repr x).val, hx, fun a ha ax => existsPrev ⟨a, ha, ax⟩⟩
    obtain ⟨a, ha⟩ := nonempty
    obtain ⟨x, hx⟩ := reprOnto ⟨a, sub a ha⟩
    have value : (repr x).val = a := congrArg Subtype.val hx
    exact minimum _ (wf.apply _) x rfl (value.symm ▸ ha)
  have extensional : Wc_ext_d X R := by
    intro a ha b hb same
    obtain ⟨x, hx⟩ := reprOnto ⟨a, ha⟩
    obtain ⟨y, hy⟩ := reprOnto ⟨b, hb⟩
    have xa : (repr x).val = a := congrArg Subtype.val hx
    have yb : (repr y).val = b := congrArg Subtype.val hy
    have xy : x = y := ext.eq_of_same_members x y (fun t => by
      rw [reprMem t x, reprMem t y, xa, yb]
      exact same (repr t).val (repr t).property)
    exact xa.symm.trans ((congrArg (fun t => (repr t).val) xy).trans yb)
  obtain_dep ⟨V, f, iso⟩ := wc_iso_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (ZF.separates_l (ZFC.models_zf_l ZC)) well extensional
  have total (x : N.Domain) : ∃ y : (fun X : M.Domain => {x // M.mem x X}) V, Rd_entry_d (repr x).val y.val f := by
    obtain_dep ⟨y, hy, xy⟩ := iso.function.2.1 (repr x).val (repr x).property
    exact ⟨⟨y, hy⟩, xy⟩
  obtain ⟨k, reads⟩ := Classical.axiomOfChoice total
  have kOnto : Function.Surjective k := by
    intro y
    obtain_dep ⟨a, ha, ay⟩ := iso.onto y.val y.property
    obtain ⟨x, hx⟩ := reprOnto ⟨a, ha⟩
    have xa : (repr x).val = a := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) iso.function).1.2 (repr x).val _ _ (reads x) (xa.symm ▸ ay))⟩
  have kMem (x y : N.Domain) : N.mem x y ↔ M.mem (k x).val (k y).val :=
    (reprMem x y).trans (iso.member _ (repr x).property _ (repr y).property
      _ (k x).property _ (k y).property (reads x) (reads y))
  have align (w : M.Domain) (acc : Acc M.mem w) :
      ∀ x : N.Domain, (j x).val = w → (j x).val = (k x).val := by
    induction acc with
    | intro w _ ih =>
      intro x eq
      apply (ZFC.models_zf_l ZC).1.eq_of_same_members
      intro a
      constructor
      · intro aj
        obtain ⟨y, hy⟩ := onto ⟨a, tr _ (j x).property _ aj⟩
        have ya : (j y).val = a := congrArg Subtype.val hy
        have edge : M.mem (j y).val (j x).val := ya.symm ▸ aj
        have moved := (kMem y x).mp ((mem y x).mpr edge)
        have alignY := ih (j y).val (eq ▸ edge) y rfl
        rw [← alignY, ya] at moved
        exact moved
      · intro ak
        obtain ⟨y, hy⟩ := kOnto ⟨a, iso.transitive _ (k x).property _ ak⟩
        have ya : (k y).val = a := congrArg Subtype.val hy
        have moved := (mem y x).mp ((kMem y x).mpr (ya.symm ▸ ak))
        have alignY := ih (j y).val (eq ▸ moved) y rfl
        rw [alignY, ya] at moved
        exact moved
  have same (x : N.Domain) : (j x).val = (k x).val := align _ (wf.apply _) x rfl
  have sameCarrier : V = U := by
    apply (ZFC.models_zf_l ZC).1.eq_of_same_members
    intro a
    constructor
    · intro av
      obtain ⟨x, hx⟩ := kOnto ⟨a, av⟩
      have atA : (k x).val = a := congrArg Subtype.val hx
      exact Eq.mp (congrArg (fun y : M.Domain => M.mem y U) ((same x).trans atA)) (j x).property
    · intro au
      obtain ⟨x, hx⟩ := onto ⟨a, au⟩
      have atA : (j x).val = a := congrArg Subtype.val hx
      exact Eq.mp (congrArg (fun y : M.Domain => M.mem y V) ((same x).symm.trans atA)) (k x).property
  exact ⟨f, sameCarrier ▸ iso, fun x => (same x).symm ▸ reads x⟩

include ZC in
private theoremₛ sharp_collapse_ordinal_l
    {N : Structure.{u}} {U : M.Domain} {nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)} (tr : M.TransitiveSet U)
    (j : N.Domain → (rt_model_l U nu).Domain) (onto : Function.Surjective j)
    (mem : ∀ x y, N.mem x y ↔ M.mem (j x).val (j y).val) (x : N.Domain) :
    N.IsOrdinal x ↔ M.IsOrdinal (j x).val := by
  let ρ : Env N 1 := ⟨fun _ => x, fun _ => x⟩
  exact (Formula.satisfies_isOrdinal_iff ρ .newest).symm.trans
    ((formula_image_l j onto mem (Formula.isOrdinal .newest) ρ).trans
      ((Formula.satisfies_isOrdinal_iff (image_env_l j ρ) .newest).trans (rt_ordinal_iff_l tr nu (ZF.modelsKP (ZFC.models_zf_l ZC)) (j x))))

include ZC in
private theoremₛ sharp_standard_task_l {ω B C T J Q j a n p : M.Domain}
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C) (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) T C ω)
    (params : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B Q) (tasks : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) J T Q)
    (hj : M.mem j J) (task : Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j a n p) :
    ∃ l F r m, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a l F r ∧ M.mem n ω ∧ M.mem m ω ∧ Fn0_d m B p := by
  obtain_dep ⟨b, bT, p', pQ, jp⟩ := (tasks j).mp hj
  obtain_dep ⟨a', aC, n', nw, bn⟩ := (labels b).mp bT
  have read : Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j a' n' p' := ⟨b, bn, jp⟩
  obtain ⟨sameCode, sameArity, sameParams⟩ := read.unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) task
  have aIn : M.mem a C := sameCode ▸ aC
  have nIn : M.mem n ω := sameArity ▸ nw
  have pIn : M.mem p Q := sameParams ▸ pQ
  obtain_dep ⟨l, F, r, code⟩ := (codes a).mp aIn
  obtain_dep ⟨m, mw, pfn⟩ := (params p).mp pIn
  exact ⟨l, F, r, m, code, nIn, mw, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) pfn⟩

/-- The standardized presentation uses the ordinal names themselves as its generators.
    Read the native constructibility sentence from the original real and recognize the
    well-founded row collapse. The full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) theorem uses the cofinal image of those same
    names. A canonical original task pool identifies the blueprint of the full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) stages. -/
theoremₛ Sharp_pure_real_d.remarkable_full_l_of_internal_em_l
    {ω θ B T Δ real X R c u Labels F Eq MemRows : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R θ real) (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B θ T Δ)) (ext : Extensional qM.model)
    (constructible : Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω real sharp_vl_sentence_m)
    (row : (fun X : M.Domain => {x // M.mem x X}) F → Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B θ T → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eqBound : ∀ a b, Rd_entry_d a b Eq → M.mem a F ∧ M.mem b F)
    (readEq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val Eq ↔ Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B θ T Δ false s t))
    (readMem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val MemRows ↔ Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B θ T Δ true s t))
    (quotientWf : WellFounded qM.model.mem) (src : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X) (reprOnto : Function.Surjective repr)
    (reprMem : ∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R)
    (nameRead : ∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val)
    (nameOrdinal : ∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, qM.model.IsOrdinal (qM.term (.gen (.inr i))))
    (nameOrder : ∀ i k : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k))))
    (nameCofinal : ∀ x : qM.model.Domain, qM.model.IsOrdinal x →
      ∃ i : (fun X : M.Domain => {x // M.mem x X}) θ, qM.model.mem x (qM.term (.gen (.inr i))))
    (empty : ∀ x, ¬ M.mem x B) (uX : M.mem u X)
    (rawEmpty : ∀ x, M.mem x X → ¬ Rd_entry_d x u R)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B u θ)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Labels) (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) T Labels ω)
    (remarkable : Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real) :
    ∃ a q Q S U f g f₀ κ H E d P,
      J_d a U ∧ Sharp_jensen_sentence_bits_d (ZFC.models_zf_l ZC) ω real ∧
      Qt_map_d F Eq q Q ∧ Wc_iso_d Q S U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ b, Rd_entry_d a b q ∧ Rd_entry_d b x f) ∧
      Wc_iso_d X R U f₀ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsCofinalSubset H κ ∧
      (∀ x, M.mem x κ ↔ M.mem x U ∧ M.IsOrdinal x) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d U P ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X U f₀ ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U P H real ∧
      ∃ nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U), ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ M.mem (j x).val (j y).val) ∧
        (∀ x, Rd_entry_d (repr x).val (j x).val f₀) ∧
        (∀ a s, row a s → Rd_entry_d a.val (j (qM.term s)).val g) ∧
        (∀ i x, Rd_entry_d i x E ↔ ∃ hi : M.mem i θ,
          (j (qM.term (.gen (.inr ⟨i, hi⟩)))).val = x) ∧
        ∃ (source : Sharp_remarkable_source_m ZC ω κ) (shift : Sharp_remarkable_l_shift_m ZC source),
          source.real = real ∧ source.X = U ∧ source.H = H ∧ source.T = T ∧
          (∀ {J Q}, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B Q → M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) J T Q →
            Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B u θ J Δ → source.J = J ∧ source.Δ = Δ) ∧
          SharpOrderIndiscernible_d shift.generator ∧
          (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
          (∀ (e : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d e →
            (∀ i k, M.SuccessorOf k.val i.val → e (shift.generator i) = shift.generator k) → e = shift.map) := by
  let gen (i : (fun X : M.Domain => {x // M.mem x X}) θ) := qM.term (.gen (.inr i))
  have θX : M.MemberSubset θ X := by
    intro i hi
    have value : (repr (gen ⟨i, hi⟩)).val = i := nameRead ⟨i, hi⟩
    exact cast (congrArg (fun x : M.Domain => M.mem x X) value) (repr (gen ⟨i, hi⟩)).property
  have ωθ : M.MemberSubset ω θ := fun i hi => cardinal.1.1.transitive ω cardinal.2 i hi
  have native := (code.vl_iff_l (ZFC.models_zf_l ZC) hw src θX ωθ repr reprOnto reprMem).mp constructible
  have rowWf := sharp_em_rows_well_founded_l qM row decode readMem quotientWf
  obtain_dep ⟨a, q, Q, S, U, f, g, layer, quotient, collapse, values, graph, nu, j, bij, mem, rows⟩ :=
    sharp_em_internal_jensen_collapse_l (ZFC.models_zf_l ZC) qM native ext row decode encode eqBound readEq readMem rowWf
  have bits := code.jensen_sentence_bits_l (ZFC.models_zf_l ZC) hw src θX ωθ repr reprOnto reprMem layer j bij.2 mem
  have tr := collapse.transitive
  obtain_dep ⟨f₀, iso, reads⟩ := sharp_standard_collapse_graph_l ZC wf ext tr
    repr reprOnto reprMem j bij.2 mem
  obtain ⟨E, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f₀ θ
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ U := cut.isSetFunctionFromTo (iso.bijection_l (ZF.modelsKP (ZFC.models_zf_l ZC))).1.1 θX
  obtain ⟨H, range⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) fn.1 fn.2.1
  have edge {i x : M.Domain} (ix : Rd_entry_d i x E) : Rd_entry_d i x f₀ := ((cut.2 i x).mp ix).2
  have entry (i : (fun X : M.Domain => {x // M.mem x X}) θ) : Rd_entry_d i.val (j (gen i)).val E := by
    have value : (repr (gen i)).val = i.val := nameRead i
    have original : Rd_entry_d i.val (j (gen i)).val f₀ :=
      cast (congrArg (fun x : M.Domain => Rd_entry_d x (j (gen i)).val f₀) value) (reads (gen i))
    exact (cut.2 i.val _).mpr ⟨i.property, original⟩
  have names i x : Rd_entry_d i x E ↔ ∃ hi : M.mem i θ, (j (gen ⟨i, hi⟩)).val = x := by
    constructor
    · intro ix
      have hi := fn.input_mem_of_pairMember ix
      exact ⟨hi, fn.1.2 i _ _ (entry ⟨i, hi⟩) ix⟩
    · rintro ⟨hi, rfl⟩
      exact entry ⟨i, hi⟩
  have en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H := by
    refine ⟨⟨⟨fn.1, fn.2.1, ?_⟩, fun i k x ix kx => (iso.bijection_l (ZF.modelsKP (ZFC.models_zf_l ZC))).1.2 i k x (edge ix) (edge kx)⟩, ?_⟩
    · intro i hi
      obtain_dep ⟨x, _, ix⟩ := fn.2.2 i hi
      exact ⟨x, (range x).mpr ⟨i, ix⟩, ix⟩
    · intro x hx
      obtain_dep ⟨i, ix⟩ := (range x).mp hx
      exact ⟨i, fn.input_mem_of_pairMember ix, ix⟩
  have HU : M.MemberSubset H U := fun x hx =>
    ((range x).mp hx).elim fun _ ix => fn.output_mem_of_pairMember ix
  have ord (x : qM.model.Domain) := sharp_collapse_ordinal_l ZC tr j bij.2 mem x
  have ordH (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, ix⟩ := (range x).mp hx
    obtain_dep ⟨hi, eq⟩ := (names i x).mp ix
    exact eq ▸ (ord (gen ⟨i, hi⟩)).mp (nameOrdinal ⟨i, hi⟩)
  have order {i k x y : M.Domain} (ix : Rd_entry_d i x E) (ky : Rd_entry_d k y E) :
      M.mem i k ↔ M.mem x y := by
    obtain_dep ⟨hi, eqx⟩ := (names i x).mp ix
    obtain_dep ⟨hk, eqy⟩ := (names k y).mp ky
    have moved := (nameOrder ⟨i, hi⟩ ⟨k, hk⟩).trans (mem (gen ⟨i, hi⟩) (gen ⟨k, hk⟩))
    change M.mem i k ↔ M.mem (j (gen ⟨i, hi⟩)).val (j (gen ⟨k, hk⟩)).val at moved
    simpa only [eqx, eqy] using moved
  have inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ :=
    ⟨⟨⟨cardinal.1.1, fn.1, fn.2.1⟩, fun i _ x ix => ordH x ((range x).mpr ⟨i, ix⟩)⟩,
      fun _ _ _ _ ik _ _ ix ky => (order ix ky).mp ik⟩
  obtain_dep ⟨κ, oκ, height⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l ZC)) tr
  have cap : M.MemberSubset H κ := fun x hx => (height x).mpr ⟨HU x hx, ordH x hx⟩
  have above (x : M.Domain) (hx : M.mem x κ) : ∃ y, M.mem y H ∧ M.mem x y := by
    obtain ⟨s, hs⟩ := bij.2 ⟨x, ((height x).mp hx).1⟩
    have eq : (j s).val = x := congrArg Subtype.val hs
    obtain ⟨i, si⟩ := nameCofinal s ((ord s).mpr (eq.symm ▸ ((height x).mp hx).2))
    exact ⟨(j (gen i)).val, (range _).mpr ⟨i.val, entry i⟩, eq ▸ (mem s (gen i)).mp si⟩
  have κNonempty : ∃ x, M.mem x κ := ⟨(j (gen ⟨ω, cardinal.2⟩)).val,
    cap _ ((range _).mpr ⟨ω, entry ⟨ω, cardinal.2⟩⟩)⟩
  have cofinal : M.IsCofinalSubset H κ :=
    ⟨⟨oκ, κNonempty, fun x hx => (above x hx).imp fun y hy => ⟨cap y hy.1, hy.2⟩⟩, cap,
      fun x => ⟨above x, fun ⟨y, hy, xy⟩ => oκ.transitive y (cap y hy) x xy⟩⟩
  obtain_dep ⟨v, vU, uv⟩ := iso.function.2.1 u uX
  have vEmpty (x : M.Domain) : ¬ M.mem x v := by
    intro xv
    obtain_dep ⟨y, yX, yx⟩ := iso.onto x (tr v vU x xv)
    exact rawEmpty y yX ((iso.member y yX u uX x (tr v vU x xv) v vU yx uv).mpr xv)
  have vEq : v = B := (ZFC.models_zf_l ZC).1.eq_of_same_members v B fun x => iff_of_false (vEmpty x) (empty x)
  have BU : M.mem B U := vEq ▸ vU
  have uB : Rd_entry_d u B f₀ := vEq ▸ uv
  obtain_dep ⟨d, P, smdl, smem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨B, BU⟩
  have target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d U P := ⟨smdl, smem⟩
  have relation i k x y (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i x f₀) (ky : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) k y f₀) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i k R ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x y P := by
    have iBound := iso.function.bound_l ix
    have kBound := iso.function.bound_l ky
    have iffMem := iso.member i iBound.1 k kBound.1 x iBound.2 y kBound.2 ix ky
    exact iffMem.trans ⟨fun xy => (smem x y).mpr ⟨iBound.2, kBound.2, xy⟩,
      fun xy => ((smem x y).mp xy).2.2⟩
  have map := smap_of_iso_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src smdl (iso.bijection_l (ZF.modelsKP (ZFC.models_zf_l ZC))) relation
  obtain ⟨codeU, indU, transport⟩ := code.isomorphic_generators_l (ZFC.models_zf_l ZC) hw src smdl map uB empty ind
    cardinal.1.1 ordH θX HU en order edge
  obtain_dep ⟨C', A', T', D', G', weak⟩ := wsk_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw d BU
  have codesEq : C' = Labels := (ZFC.models_zf_l ZC).1.eq_of_same_members C' Labels fun x => (weak.codes x).trans (codes x).symm
  subst C'
  have labelsEq : T' = T := (ZFC.models_zf_l ZC).1.eq_of_same_members T' T fun x => (weak.labels x).trans (labels x).symm
  subst T'
  obtain_dep ⟨source, shift, realEq, layerEq, generatorsEq, labelEq, indClass, defines, unique⟩ :=
    Sharp_pure_real_d.remarkable_full_l_l (ZC := ZC) codeU hw wf layer height empty target weak
      cardinal en.1.1 inc cofinal indU remarkable
  have sameBlueprint {J Q : M.Domain} (params : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B Q)
      (tasks : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) J T Q) (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B u θ J Δ) :
      source.J = J ∧ source.Δ = Δ := by
    have atTarget : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d U B B H J Δ := transport
      (fun hj task => sharp_standard_task_l ZC codes labels params tasks hj task) bp
    have baseEq : source.B = B := (ZFC.models_zf_l ZC).1.eq_of_same_members source.B B fun x =>
      iff_of_false (source.empty x) (empty x)
    obtain_dep ⟨C₀, Q₀, S₀, P₀, T₀, A₀, F₀, family⟩ := source.family
    have codesMatch : C₀ = Labels := scode_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 family.codes codes
    have labPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) T₀ Labels ω := codesMatch ▸ family.labels
    have parPool : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B Q₀ := baseEq ▸ family.params
    have labelsEq : T₀ = T := (ZFC.models_zf_l ZC).1.eq_of_same_members T₀ T fun x =>
      (labPool x).trans (labels x).symm
    have paramsEq : Q₀ = Q := (ZFC.models_zf_l ZC).1.eq_of_same_members Q₀ Q fun x =>
      (parPool x).trans (params x).symm
    have domain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.J T Q := labelsEq ▸ paramsEq ▸ family.domain
    have tasksEq : source.J = J := (ZFC.models_zf_l ZC).1.eq_of_same_members source.J J fun x =>
      (domain x).trans (tasks x).symm
    have sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.c U source.R := layerEq ▸ source.src
    obtain ⟨cEq, _⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 sourceModel target
    have rebased : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d U B B H J source.Δ :=
      cEq ▸ layerEq ▸ baseEq ▸ generatorsEq ▸ tasksEq ▸ source.blueprint
    exact ⟨tasksEq, rebased.unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 atTarget⟩
  exact ⟨a, q, Q, S, U, f, g, f₀, κ, H, E, d, P, layer, bits, quotient, collapse, values, graph, iso, en, cofinal,
    height, target, map, codeU, nu, j, bij, mem, reads, rows, names, source, shift, realEq, layerEq, generatorsEq,
    labelEq, sameBlueprint, indClass, defines, unique⟩

end YesMetaZFC.SetTheory.InnerModel
