import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula.ActiveExtenderNumberedRows
import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula.ActiveExtenderBooleanSyntax
import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula.ActiveExtenderBooleanFormula

theorem Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula :
  ∀ {m d l : Nat}
  (piece test bound : Fin m → Fin d)
  (leaves : Fin l → YesMetaZFC.SetTheory.Definitional.Project.Formula 1 d)
  (_ : ∀ i, YesMetaZFC.SetTheory.InnerModel.Pr_delta_d (leaves i))
  (_ : ∀ i, (leaves i).FreeClosed)
  (table : (Fin (m + l) → Bool) → Bool),
  ∃ ψ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (d + 5),
    YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
      let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
      let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
      let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
      let pair := YesMetaZFC.SetTheory.KPair_d M
      let seq := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
      let active (X E F zero one A : M.Domain) :=
        ∀ p, M.mem p A ↔ M.mem p X ∧
          ((∃ x, M.mem x X ∧ M.mem x E ∧ pair p zero x) ∨
            ∃ a T q U, M.mem a X ∧ M.mem T X ∧ pair p one q ∧
              pair q a T ∧ entry a U F ∧ M.mem T U)
      let atom (ω κ L X F D g ξ : M.Domain) :=
        M.mem ξ L ∧ M.mem g X ∧
          ∃ C, seq κ C g ∧ M.IsRangeOf I C g ∧
            ∀ p, M.mem p D ↔ ∃ a T, pair p a T ∧
              (∃ m, M.mem m ω ∧ seq m ξ a) ∧ M.mem T C ∧ ∃ U, entry a U F ∧ M.mem T U
      ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ : M.Domain}
        (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
        (source : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X)
        (target : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E β Y)
        (sourceCode : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
        (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E β)
        (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d μ X) (μY : M.mem μ Y)
        (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo I f μ θ)
        (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y B j)
        (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j κ k)
        (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I j κ L S₀ F)
        (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
        (activeCode : active X E F zero one A) (ne : zero ≠ one)
        (oneX : M.mem one X) (limL : M.IsLimitOrdinal L)
        (heightL : YesMetaZFC.SetTheory.InnerModel.Ra_height_d L X)
        (passive : YesMetaZFC.SetTheory.Internal.Spred_d I c X E R₀)
        (input : YesMetaZFC.SetTheory.Env
          (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R₀) passive.1.2.1) d),
        let truth : Fin (m + l) → Prop := Fin.addCases (motive := fun _ => Prop)
          (fun i => atom ω κ L X F (input.bound (piece i)).val (input.bound (test i)).val
            (input.bound (bound i)).val)
          (fun i => YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies input (leaves i))
        (∃ values : Fin (m + l) → Bool, table values = true ∧
          ∀ i, values i = true ↔ truth i) ↔
        ∃ D b δ : {x // M.mem x X}, atom ω κ L X F D.val b.val δ.val ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
            (((((input.push δ).push b).push D).push ⟨κ, crit.source⟩).push
              ⟨ω, sourceCode.omega_mem⟩) ψ := by
  intro m d l piece test bound leaves delta closedLeaves table
  let Tree := YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean m d
  let holds {N : YesMetaZFC.SetTheory.Structure}
      (input : YesMetaZFC.SetTheory.Env N d) (bits : Fin m → Prop) (tree : Tree) :=
    YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean.holds input bits tree
  have realize (n : Nat) :
      ∀ (leaf : Fin n → Tree) (accept : (Fin n → Bool) → Bool),
        ∃ tree : Tree, ∀ {N : YesMetaZFC.SetTheory.Structure}
          (input : YesMetaZFC.SetTheory.Env N d) (bits : Fin m → Prop),
            holds input bits tree ↔
              ∃ values : Fin n → Bool, accept values = true ∧
                ∀ i, values i = true ↔ holds input bits (leaf i) := by
    induction n with
    | zero =>
      intro leaf accept
      let nil : Fin 0 → Bool := Fin.elim0
      by_cases yes : accept nil = true
      · refine ⟨.passive (YesMetaZFC.SetTheory.InnerModel.pr_base_m .truth) (.pure .truth)
          (YesMetaZFC.SetTheory.InnerModel.pr_base_closed_l _ True.intro), ?_⟩
        intro N input bits
        simp only [holds, YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean.holds,
          YesMetaZFC.SetTheory.InnerModel.pr_base_m, YesMetaZFC.SetTheory.Internal.source_core_l,
          YesMetaZFC.SetTheory.Internal.spred_core_l,
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_truth_iff]
        exact ⟨fun _ => ⟨nil, yes, fun i => i.elim0⟩, fun _ => True.intro⟩
      · refine ⟨.passive (YesMetaZFC.SetTheory.InnerModel.pr_base_m .falsum) (.pure .falsum)
          (YesMetaZFC.SetTheory.InnerModel.pr_base_closed_l _ True.intro), ?_⟩
        intro N input bits
        simp only [holds, YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean.holds,
          YesMetaZFC.SetTheory.InnerModel.pr_base_m, YesMetaZFC.SetTheory.Internal.source_core_l,
          YesMetaZFC.SetTheory.Internal.spred_core_l,
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_falsum_iff]
        refine ⟨False.elim, ?_⟩
        rintro ⟨values, hv, _⟩
        have same : values = nil := funext fun i => i.elim0
        exact yes (same ▸ hv)
    | succ n ih =>
      intro leaf accept
      obtain ⟨yes, readYes⟩ := ih (fun i => leaf i.succ)
        (fun values => accept (YesMetaZFC.SetTheory.fin_cases true values))
      obtain ⟨no, readNo⟩ := ih (fun i => leaf i.succ)
        (fun values => accept (YesMetaZFC.SetTheory.fin_cases false values))
      refine ⟨.disj (.conj (leaf 0) yes) (.conj (.neg (leaf 0)) no), ?_⟩
      intro N input bits
      change (holds input bits (leaf 0) ∧ holds input bits yes) ∨
        (¬ holds input bits (leaf 0) ∧ holds input bits no) ↔ _
      rw [readYes input bits, readNo input bits]
      constructor
      · rintro (⟨head, values, valid, tail⟩ | ⟨head, values, valid, tail⟩)
        · refine ⟨YesMetaZFC.SetTheory.fin_cases true values, valid, ?_⟩
          intro i
          refine YesMetaZFC.SetTheory.fin_cases ?_ (fun j => ?_) i
          · exact iff_of_true rfl head
          · exact tail j
        · refine ⟨YesMetaZFC.SetTheory.fin_cases false values, valid, ?_⟩
          intro i
          refine YesMetaZFC.SetTheory.fin_cases ?_ (fun j => ?_) i
          · exact iff_of_false Bool.false_ne_true head
          · exact tail j
      · rintro ⟨values, valid, correct⟩
        let tail (i : Fin n) := values i.succ
        have same : YesMetaZFC.SetTheory.fin_cases (p := fun _ => Bool) (values 0) tail = values :=
          funext fun i => YesMetaZFC.SetTheory.fin_cases rfl (fun _ => rfl) i
        cases head : values 0 with
        | false =>
          have good : accept (YesMetaZFC.SetTheory.fin_cases false tail) = true :=
            (congrArg accept (show YesMetaZFC.SetTheory.fin_cases false tail = values from head ▸ same)).trans valid
          refine Or.inr ⟨fun h => ?_, tail, good, fun j => correct j.succ⟩
          exact Bool.noConfusion (head.symm.trans ((correct 0).mpr h))
        | true =>
          have good : accept (YesMetaZFC.SetTheory.fin_cases true tail) = true :=
            (congrArg accept (show YesMetaZFC.SetTheory.fin_cases true tail = values from head ▸ same)).trans valid
          exact Or.inl ⟨(correct 0).mp head, tail, good, fun j => correct j.succ⟩
  let leaf : Fin (m + l) → Tree :=
    Fin.addCases (motive := fun _ => Tree)
      (fun i => .atom i) (fun i => .passive (leaves i) (delta i) (closedLeaves i))
  let slots (i : Fin m) : YesMetaZFC.SetTheory.InnerModel.MomegaExtenderSlots d :=
    ⟨piece i, test i, bound i⟩
  obtain ⟨tree, evaluation⟩ := realize (m + l) leaf table
  obtain ⟨ψ, sigma, closed, read⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_uniform_original_boolean_formula_l slots tree
  refine ⟨ψ, sigma, closed, ?_⟩
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀
  intro lim ob ab source target sourceCode acceptable height μY large emb crit derived family
  intro activeCode ne oneX limL heightL passive input
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let bits (i : Fin m) : Prop :=
    YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d Kp ω κ L X F
      (input.bound (piece i)).val (input.bound (test i)).val (input.bound (bound i)).val
  let truth : Fin (m + l) → Prop := Fin.addCases (motive := fun _ => Prop) bits
    (fun i => YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies input (leaves i))
  have leafRead (i : Fin (m + l)) : holds input bits (leaf i) ↔ truth i := by
    refine Fin.addCases (motive := fun j => holds input bits (leaf j) ↔ truth j)
      (fun j => ?_) (fun j => ?_) i
    · simp only [leaf, truth, Fin.addCases_left, holds,
        YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean.holds]
    · simp only [leaf, truth, Fin.addCases_right, holds,
        YesMetaZFC.SetTheory.InnerModel.MomegaExtenderBoolean.holds]
  have sourceRead :
      holds input bits tree ↔ ∃ values : Fin (m + l) → Bool, table values = true ∧
        ∀ i, values i = true ↔ truth i := (evaluation input bits).trans
    ⟨fun ⟨v, hv, readBit⟩ => ⟨v, hv, fun i => (readBit i).trans (leafRead i)⟩,
      fun ⟨v, hv, readBit⟩ => ⟨v, hv, fun i => (readBit i).trans (leafRead i).symm⟩⟩
  have native := sourceRead.symm.trans (read Z lim ob ab source target sourceCode acceptable height μY large
    emb crit derived family activeCode ne oneX limL heightL passive input)
  simp only [truth, bits, YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d,
    YesMetaZFC.SetTheory.InnerModel.Momega_extender_fragment_d] at native
  exact native
