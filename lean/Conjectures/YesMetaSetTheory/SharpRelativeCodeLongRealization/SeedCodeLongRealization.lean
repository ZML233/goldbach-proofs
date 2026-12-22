import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeBlueprintInverse
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.BlueprintLongSetCollapse
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintStretchMap

/-! # 原参数码的长项商及传递坍塌上的移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 从原参数实数图恢复蓝图，并在任意给定的序数长度上实际构造其项商。
    使用同一坍塌传输保序重编号，原传递种子及其所有成员由常元原样读回。 -/
theoremₛ sharp_seed_code_long_realization_l
    {ω θ κ α B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D L)
    (BX : M.MemberSubset B X) (κX : M.MemberSubset κ X) (HX : M.MemberSubset H X)
    (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G Qf W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J G)
    (shape : ∀ p U v, Rd_entry_d p U G → M.mem v U →
      ∃ j f n q, M.mem j J ∧ Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j f n p ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q n v)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (h : (fun X : M.Domain => {x // M.mem x X}) α → (fun X : M.Domain => {x // M.mem x X}) α)
    (grows : ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val) :
    ∃ Δ U,
      (∀ j, M.mem j Δ ↔ M.mem j J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω G j) ∧
      (∀ p V, Rd_entry_d p V G → Sharp_seed_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ p V) ∧
      M.TransitiveSet U ∧
      ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ),
      ∃ nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U),
      ∃ k : qM.model.Domain → (rt_model_l U nu).Domain,
      ∃ j : (rt_model_l U nu).Domain → (rt_model_l U nu).Domain,
        Function.Injective k ∧ Function.Surjective k ∧ Pe_d k ∧ Pe_d j ∧
        (∀ t, j (k (qM.term t)) = k (qM.term (bl_rename_m (ZFC.models_zf_l ZC) h t))) ∧
        (∀ x, ∀ hx : x = seedSet ∨ M.mem x seedSet,
          (k (qM.term (.gen (.inl ⟨x, seed x hx⟩)))).val = x) ∧
        (∀ b : (fun X : M.Domain => {x // M.mem x X}) B, j (k (qM.term (.gen (.inl b)))) = k (qM.term (.gen (.inl b)))) ∧
        (∀ x : (rt_model_l U nu).Domain, M.mem x.val seedSet ↔ M.mem (j x).val seedSet) ∧
        (∀ i t : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val t.val →
          M.mem (k (qM.term (.gen (.inr i)))).val (k (qM.term (.gen (.inr t)))).val) ∧
        (∀ i : (fun X : M.Domain => {x // M.mem x X}) α, M.mem i.val (h i).val →
          M.mem (k (qM.term (.gen (.inr i)))).val (j (k (qM.term (.gen (.inr i))))).val) ∧
        ∃ o p B₀ A₀ words F eqs classes rel q f g,
          (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
          Ep_alphabet_d α B₀ A₀ o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A₀ words ∧
          M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T words ∧ Qt_map_d F eqs q classes ∧
          Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
          (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
          ∀ a l w s, M.mem a F → KPair_d M a l w →
            Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T L H o p l w s →
            Rd_entry_d a (k (qM.term s)).val g := by
  have cover : M.MemberSubset ω θ := card.1.transitive ω above
  obtain_dep ⟨Δ, bits, bp, ind⟩ :=
    sharp_seed_blueprint_of_code_graph_l (ZFC.models_zf_l ZC) hw family graph read cover en inc
  let base : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T := .gen (.inl ⟨seedSet, seed seedSet (Or.inl rfl)⟩)
  let Eval := bl_finite_source_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base
  have types : Bl_types_d (ZFC.models_zf_l ZC) ω B α T (fun j => M.mem j Δ) := Eval.blueprint_types_l (ZFC.models_zf_l ZC)
  obtain ⟨qM⟩ := types.model_l (ZFC.models_zf_l ZC) ⟨base⟩
  have ext := qM.extensional_l Eval (smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 tr (ZFC.models_zf_l ZC).1)
  obtain_dep ⟨o, p, B₀, A₀, words, F, eqs, classes, rel, U, q, f, g,
    actualBase, alphabet, seqs, terms, quotient, iso, values, edge, nu, k, bij, member, rows⟩ :=
    Bl_model_m.long_internal_collapse_rows_l ZC hw wf card above ord oa en inc src tr weak BX HX cap
      family bp ind qM ext
  obtain ⟨shift, _, elementary, action⟩ :=
    bl_stretch_elementary_l (ZFC.models_zf_l ZC) src tr weak BX hw oa oa ord κX HX cap ind family bp
      cover en inc witness base base qM qM h grows
  let N := rt_model_l U nu
  let inv (x : N.Domain) := Classical.choose (bij.2 x)
  have onto (x : N.Domain) : k (inv x) = x := Classical.choose_spec (bij.2 x)
  let j (x : N.Domain) : N.Domain := k (shift (inv x))
  have transfer (t : qM.model.Domain) : j (k t) = k (shift t) :=
    congrArg (fun a => k (shift a)) (bij.1 (onto (k t)))
  have shiftTerm (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T) :
      j (k (qM.term t)) = k (qM.term (bl_rename_m (ZFC.models_zf_l ZC) h t)) :=
    (transfer (qM.term t)).trans (congrArg k (action t))
  have collapseElementary : Pe_d k := fun φ _ ρ => formula_image_l k bij.2 member φ ρ
  have shiftElementary : Pe_d j := by
    intro n φ closed ρ
    let η := image_env_l (M := N) (N := qM.model) inv ρ
    have before : (image_env_l k η).bound = ρ.bound := funext fun i => onto (ρ.bound i)
    have after : (image_env_l k (image_env_l shift η)).bound = (image_env_l j ρ).bound := rfl
    exact (Formula.closed_env_l φ closed before).symm.trans
      ((collapseElementary φ closed η).symm.trans ((elementary φ closed η).trans
        ((collapseElementary φ closed (image_env_l shift η)).trans
          (Formula.closed_env_l φ closed after))))
  let cn (b : (fun X : M.Domain => {x // M.mem x X}) B) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T := .gen (.inl b)
  let on (i : (fun X : M.Domain => {x // M.mem x X}) α) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T := .gen (.inr i)
  have fixedNames (b : (fun X : M.Domain => {x // M.mem x X}) B) : j (k (qM.term (cn b))) = k (qM.term (cn b)) :=
    shiftTerm (cn b)
  let Source := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1
  have namedValue (u : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain) (b : (fun X : M.Domain => {x // M.mem x X}) B) :
      (Eval.value u (cn b)).val = b.val :=
    bl_value_spec_l (ZFC.models_zf_l ZC) src weak BX hw u (cn b)
  have evalMember {u : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain} {s t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T}
      (hu : Eval.valid [s,t] u) :
      qM.model.mem (qM.term s) (qM.term t) ↔
        M.mem (Eval.value u s).val (Eval.value u t).val :=
    (qM.mem_iff s t).trans ((Eval.mem_iff s t hu).trans (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 _ _))
  have fixedMember (b d : (fun X : M.Domain => {x // M.mem x X}) B) :
      qM.model.mem (qM.term (cn b)) (qM.term (cn d)) ↔ M.mem b.val d.val := by
    obtain ⟨u, hu⟩ := Eval.place [cn b, cn d]
    simpa only [namedValue] using evalMember hu
  have changeName {u : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain} {t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) ω B α T} {b d : (fun X : M.Domain => {x // M.mem x X}) B}
      (hu : Eval.valid [t, cn b] u) : Eval.valid [t, cn d] u := by
    have sub (a : (fun X : M.Domain => {x // M.mem x X}) α) (ha : a ∈ bl_support_l (ZFC.models_zf_l ZC) [t, cn d]) :
        a ∈ bl_support_l (ZFC.models_zf_l ZC) [t, cn b] := by
      obtain ⟨s, ht, ab⟩ := (bl_support_iff_l (ZFC.models_zf_l ZC)).mp ha
      rcases (show s = t ∨ s = cn d from by simpa using ht) with same | isName
      · have oldTerm : s ∈ [t, cn b] := List.mem_cons.mpr (Or.inl same)
        exact (bl_support_iff_l (ZFC.models_zf_l ZC)).mpr ⟨s, oldTerm, ab⟩
      · simp [isName, cn, Wt_term_m.ord_support] at ab
    have old : Bl_finite_place_d (ZFC.models_zf_l ZC) Subtype.val H [t, cn b] u := hu
    change Bl_finite_place_d (ZFC.models_zf_l ZC) Subtype.val H [t, cn d] u
    exact ⟨fun a ha => old.1 a (sub a ha), fun a a' ha ha' aa' => old.2 a a' (sub a ha) (sub a' ha') aa'⟩
  have belowName (b : (fun X : M.Domain => {x // M.mem x X}) B) (inside : M.MemberSubset b.val B) (x : qM.model.Domain) :
      qM.model.mem x (qM.term (cn b)) →
        ∃ d : (fun X : M.Domain => {x // M.mem x X}) B, M.mem d.val b.val ∧ x = qM.term (cn d) := by
    obtain ⟨t, rfl⟩ := qM.onto x
    intro hx
    obtain ⟨u, hu⟩ := Eval.place [t, cn b]
    have inb : M.mem (Eval.value u t).val b.val :=
      namedValue u b ▸ (evalMember hu).mp hx
    let d : (fun X : M.Domain => {x // M.mem x X}) B := ⟨(Eval.value u t).val, inside _ inb⟩
    have eq : Eval.value u t = Eval.value u (cn d) :=
      Subtype.ext (namedValue u d).symm
    exact ⟨d, inb, (qM.eq_iff _ _).mpr
      ((Eval.eq_iff t (cn d) (changeName hu)).mpr eq)⟩
  have literal : ∀ x, (x = seedSet ∨ M.mem x seedSet) →
      ∀ hx : M.mem x B, (k (qM.term (cn ⟨x, hx⟩))).val = x := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro hx hxB
      let b : (fun X : M.Domain => {x // M.mem x X}) B := ⟨x, hxB⟩
      have within (y : M.Domain) (hy : M.mem y x) : y = seedSet ∨ M.mem y seedSet :=
        Or.inr (hx.elim (fun same => same ▸ hy) (fun inside => transSeed x inside y hy))
      change (k (qM.term (cn b))).val = x
      apply (ZFC.models_zf_l ZC).1.eq_of_same_members
      intro y
      constructor
      · intro hy
        let yU : N.Domain := ⟨y, iso.transitive _ (k (qM.term (cn b))).property y hy⟩
        obtain ⟨r, ry⟩ := bij.2 yU
        have hit : M.mem (k r).val (k (qM.term (cn b))).val :=
          (congrArg Subtype.val ry).symm ▸ hy
        obtain ⟨d, dy, rep⟩ := belowName b (fun a ha => seed a (within a ha)) r ((member _ _).mpr hit)
        have equal : y = d.val := (congrArg Subtype.val ry).symm.trans
          ((congrArg (fun q₀ => (k q₀).val) rep).trans (ih d.val dy (within d.val dy) d.property))
        exact equal.symm ▸ dy
      · intro hy
        let d : (fun X : M.Domain => {x // M.mem x X}) B := ⟨y, seed y (within y hy)⟩
        have hit : M.mem (k (qM.term (cn d))).val (k (qM.term (cn b))).val :=
          (member _ _).mp ((fixedMember d b).mpr hy)
        exact ih y hy (within y hy) d.property ▸ hit
  have orderNames (i t : (fun X : M.Domain => {x // M.mem x X}) α) (it : M.mem i.val t.val) :
      M.mem (k (qM.term (on i))).val (k (qM.term (on t))).val := by
    obtain ⟨u, hu⟩ := Eval.place [on i, on t]
    have placement : Bl_finite_place_d (ZFC.models_zf_l ZC) Subtype.val H [on i, on t] u := hu
    have inLeft : i ∈ bl_support_l (ZFC.models_zf_l ZC) [on i, on t] :=
      (bl_support_iff_l (ZFC.models_zf_l ZC)).mpr ⟨on i, by simp, by simp [on, Wt_term_m.ord_support]⟩
    have inRight : t ∈ bl_support_l (ZFC.models_zf_l ZC) [on i, on t] :=
      (bl_support_iff_l (ZFC.models_zf_l ZC)).mpr ⟨on t, by simp, by simp [on, Wt_term_m.ord_support]⟩
    have left : Eval.value u (on i) = u i := bl_value_gen_l (ZFC.models_zf_l ZC) src weak BX hw u i
    have right : Eval.value u (on t) = u t := bl_value_gen_l (ZFC.models_zf_l ZC) src weak BX hw u t
    apply (member _ _).mp
    apply (evalMember hu).mpr
    rw [left, right]
    exact placement.2 i t inLeft inRight it
  have seedPredicate (x : N.Domain) : M.mem x.val seedSet ↔ M.mem (j x).val seedSet := by
    let sb : (fun X : M.Domain => {x // M.mem x X}) B := ⟨seedSet, seed seedSet (Or.inl rfl)⟩
    let name := k (qM.term (cn sb))
    have nameVal : name.val = seedSet := literal seedSet (Or.inl rfl) sb.property
    have nameFixed : j name = name := fixedNames sb
    let ρ : Env N 2 := ⟨Fin.cases x (fun _ => name), fun _ => name⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    have closed : φ.FreeClosed := ⟨rfl, rfl⟩
    have transported := (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
      ((shiftElementary φ closed ρ).trans
        (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))
    change M.mem x.val name.val ↔ M.mem (j x).val (j name).val at transported
    simpa only [nameFixed, nameVal] using transported
  have moved (i : (fun X : M.Domain => {x // M.mem x X}) α) (hi : M.mem i.val (h i).val) :
      M.mem (k (qM.term (on i))).val (j (k (qM.term (on i)))).val := by
    have eq : j (k (qM.term (on i))) = k (qM.term (on (h i))) := shiftTerm (on i)
    exact eq.symm ▸ orderNames i (h i) hi
  exact ⟨Δ, U, bits, fun p V entry => sharp_seed_recovered_code_l (ZFC.models_zf_l ZC) family power graph bits entry
      (fun v hv => shape p V v entry hv),
    iso.transitive, qM, nu, k, j, bij.1, bij.2, collapseElementary, shiftElementary,
    shiftTerm, fun x hx => literal x hx (seed x hx), fixedNames, seedPredicate, orderNames, moved,
    o, p, B₀, A₀, words, F, eqs, classes, rel, q, f, g, actualBase, alphabet, seqs,
    terms, quotient, iso, values, edge, rows⟩

end YesMetaZFC.SetTheory.InnerModel
