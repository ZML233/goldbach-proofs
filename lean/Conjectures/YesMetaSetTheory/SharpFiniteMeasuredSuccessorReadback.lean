import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredHistory
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate
import YesMetaZFC.SetTheory.InnerModel.RankClass
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredWindowReadback
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorReadback

theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U X R H A₀ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := fun a : M.Domain => YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
  let readWindow := fun (a D b Y G : M.Domain) (ha : M.mem a Y)
      (hY : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a Y) (e : (L a).Domain → (L a).Domain)
      {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) =>
    let T := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ⟨⟨a, ha⟩⟩
    let lift : T.Domain → (L a).Domain := fun x => ⟨x.val, hY.transitive_l Z x.property⟩
    let query : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 2) :=
      YesMetaZFC.SetTheory.lr_rel_m
        (YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_m p .newest (fun i => .bound i.succ))
        .newest (fun i => .bound i.succ)
    ∀ g : Fin n → T.Domain, (∀ i, M.mem (g i).val G) →
      (∀ i j, i < j → M.mem (g i).val (g j).val) →
      let ρ : YesMetaZFC.SetTheory.Env T n := ⟨g, fun _ => ⟨a, ha⟩⟩
      let η := ((YesMetaZFC.SetTheory.image_env_l lift ρ).push (lift ⟨a, ha⟩)).push ⟨Y, hY⟩
      (M.mem b D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
        (fun x : T.Domain => M.mem x.val a) ρ p) ∧
      ∀ k : Nat, M.mem b D ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
        (Nat.rec η (fun _ τ => YesMetaZFC.SetTheory.image_env_l e τ) k) query
  let edge := fun (zero a D : M.Domain) =>
    ∃ (S₁ S₂ : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m Z ω κ U a)
      (f : M.Domain → M.Domain) (e : (L a).Domain → (L a).Domain)
      (h₁ : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a S₁.X)
      (h₂ : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a S₂.X)
      (h₁' : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a (f S₁.X))
      (h₂' : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a (f S₂.X))
      (ha₁' : M.mem a (f S₁.X)) (ha₂' : M.mem a (f S₂.X)),
      S₁.B = zero ∧ S₂.B = zero ∧ S₁.D = D ∧ S₂.D = D ∧ S₁.X = S₂.X ∧
      f a = a ∧ f D = D ∧ M.mem κ (f κ) ∧
      (∀ x, M.mem x κ → f x = x) ∧
      (∀ x : (L a).Domain, (e x).val = f x.val) ∧
      YesMetaZFC.SetTheory.Pe_d (M := L a) (N := L a) e ∧
      (∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n),
        p.FreeClosed → ∀ ρ : YesMetaZFC.SetTheory.Env (L a) n,
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : (L a).Domain => M.mem x.val a) ρ p ↔
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : (L a).Domain => M.mem x.val a) (YesMetaZFC.SetTheory.image_env_l e ρ) p) ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d a (f S₁.α) (f S₁.X) ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d a (f S₂.α) (f S₂.X) ∧
      M.IsSetBijectionFromTo I (f S₁.E) (f κ) (f S₁.H) ∧
      M.IsSetBijectionFromTo I (f S₂.E) (f κ) (f S₂.H) ∧
      M.IsIncreasingOrdinalSequence I (f S₁.E) (f κ) ∧
      M.IsIncreasingOrdinalSequence I (f S₂.E) (f κ) ∧
      M.MemberSubset (f S₁.H) (f S₁.X) ∧ M.MemberSubset (f S₂.H) (f S₂.X) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ (f S₁.E) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ (f S₂.E) ∧
      M.mem κ (f S₁.H) ∧ M.mem κ (f S₂.H) ∧
      ∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
        ∃ len q l P r num bit : M.Domain,
          YesMetaZFC.SetTheory.Internal.Num_d n len ∧
          YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l P r ∧
          YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
          YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
          readWindow a D bit S₁.X S₁.H S₁.name_mem h₁ e p ∧
          readWindow a D bit S₂.X S₂.H S₂.name_mem h₂ e p ∧
          readWindow a D bit (f S₁.X) (f S₁.H) ha₁' h₁' e p ∧
          readWindow a D bit (f S₂.X) (f S₂.H) ha₂' h₂' e p
  YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H A₀ →
  M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ →
  YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U →
  ((∀ {zero n m s t : M.Domain}, (∀ x, ¬ M.mem x zero) →
      M.mem n ω → M.mem m ω → M.mem zero n → M.MemberSubset n m →
      M.SuccessorOf t s → M.mem t n →
      ∃ F G a D,
        YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ n F ∧
        YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ m G ∧
        M.IsRestrictionOf I F G n ∧
        M.PairMember I s a F ∧ M.PairMember I t D F ∧
        M.PairMember I s a G ∧ M.PairMember I t D G ∧ edge zero a D) ∧
    ∃ zero one two n m F G A₁ A₂,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
      M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ n F ∧
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ m G ∧
      M.IsRestrictionOf I F G n ∧
      M.PairMember I one A₁ F ∧ M.PairMember I two A₂ F ∧
      M.PairMember I one A₁ G ∧ M.PairMember I two A₂ G ∧
      edge zero A₀ A₁ ∧ edge zero A₁ A₂) := by
  intro M C ω κ U X R H A₀ Z I L readWindow edge code hw card above measure
  have present {zero a D : M.Domain}
      (w : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m
        Z ω κ U zero a D measure) : edge zero a D := by
    let S₁ := w.agreement.short_source
    let S₂ := w.agreement.long_source
    let left := w.short_window
    let right := w.long_window
    have sameImage : left.image = right.image := funext fun x =>
      YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d.unique_l
        (left.diagonal x) (right.diagonal x)
    have rightInClass : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a (left.image S₂.X) :=
      sameImage.symm ▸ right.target_in_class_l
    have rightName : M.mem a (left.image S₂.X) :=
      sameImage.symm ▸ right.name_mem
    refine ⟨S₁, S₂, left.image, left.shift,
      YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m.in_class_l Z S₁,
      YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m.in_class_l Z S₂,
      left.target_in_class_l, rightInClass, left.name_mem, rightName, ?_⟩
    refine ⟨w.agreement.empty_names.1, w.agreement.empty_names.2,
      w.agreement.codes.1, w.agreement.codes.2, w.agreement.layer.2.1,
      left.fixed_name, ?_, left.critical_move, left.fixed_below, left.action,
      w.normal.elementary, (fun {_} p closed ρ => w.normal.expanded p closed ρ), ?_⟩
    · have codeEq : S₁.D = D := w.agreement.codes.1
      have imageEq : left.image S₁.D = left.image D :=
        congrArg (fun x : M.Domain => left.image x) codeEq
      exact imageEq.symm.trans (left.fixed_code.trans codeEq)
    refine ⟨left.layer, sameImage.symm ▸ right.layer,
      left.enumeration, sameImage.symm ▸ right.enumeration,
      left.increasing, sameImage.symm ▸ right.increasing,
      left.inside, sameImage.symm ▸ right.inside,
      w.critical_rows.1, sameImage.symm ▸ w.critical_rows.2,
      left.critical_in_window, sameImage.symm ▸ right.critical_in_window, ?_⟩
    intro n p closed
    obtain ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω,
      sourceLeft, sourceRight, targetLeft, targetRight⟩ := w.read p closed
    refine ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω, ?_, ?_, ?_, ?_⟩
    · intro g hg ordered
      exact ⟨(sourceLeft g hg ordered).1, (sourceLeft g hg ordered).2.1⟩
    · intro g hg ordered
      exact ⟨(sourceRight g hg ordered).1, (sourceRight g hg ordered).2.1⟩
    · exact targetLeft
    · have readAtImage (f : M.Domain → M.Domain) (hf : right.image = f)
          (ha : M.mem a (f S₂.X))
          (hY : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a (f S₂.X)) :
          readWindow a D bit (f S₂.X) (f S₂.H) ha hY left.shift p := by
        cases hf
        exact targetRight
      exact readAtImage left.image sameImage.symm rightName rightInClass
  constructor
  · intro zero n m s t empty nω mω zeroIn lengths next inShort
    obtain ⟨F, G, a, D, short, long, cut, prior, row, priorG, rowG, ⟨w⟩⟩ :=
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d.measured_successor_readback_l
        C code hw card above measure empty nω mω zeroIn lengths next inShort
    exact ⟨F, G, a, D, short, long, cut, prior, row, priorG, rowG, present w⟩
  · obtain ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
      short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, first, second, _, _⟩ :=
      YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d.measured_two_successors_readback_l
        C code hw card above measure
    exact ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
      short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, present first, present second⟩
