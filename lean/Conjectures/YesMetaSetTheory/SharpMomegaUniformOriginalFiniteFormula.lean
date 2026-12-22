import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.Card.Finite
import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalFiniteFormula.ActiveExtenderFiniteFormula
import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalFiniteFormula.ActiveExtenderFiniteColumns

theorem Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalFiniteFormula :
  ∀ (universal negated usePointA usePointG usePointB : Bool),
  ∃ ψ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 9,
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
      let readSlot (usePoint : Bool) (x parameter : M.Domain) : M.Domain :=
        match usePoint with
        | false => parameter
        | true => x
      let signed (P : Prop) : Prop :=
        match negated with
        | false => P
        | true => ¬ P
      let quantify (G : M.Domain) (P : M.Domain → Prop) : Prop :=
        match universal with
        | false => ∃ x, M.mem x G ∧ P x
        | true => ∀ x, M.mem x G → P x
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
        (G a t ξ : {x // M.mem x X}),
        (YesMetaZFC.SetTheory.Finite_d I ω G.val ∧ quantify G.val (fun x =>
          signed (atom ω κ L X F (readSlot usePointA x a.val)
            (readSlot usePointG x t.val) (readSlot usePointB x ξ.val)))) ↔
        ∃ D b δ : {x // M.mem x X}, atom ω κ L X F D.val b.val δ.val ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
            (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ, G, a, t, ξ].get i,
              fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
              YesMetaZFC.SetTheory.Env
                (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R₀) passive.1.2.1) 9) ψ := by
  intro universal negated usePointA usePointG usePointB
  let slot (usePoint : Bool) : YesMetaZFC.SetTheory.InnerModel.MomegaAtomSlot :=
    match usePoint with
    | false => .parameter
    | true => .point
  let quantifier : YesMetaZFC.SetTheory.InnerModel.MomegaFiniteQuantifier :=
    match universal with
    | false => .some
    | true => .all
  let literal : YesMetaZFC.SetTheory.InnerModel.MomegaExtenderLiteral :=
    ⟨slot usePointA, slot usePointG, slot usePointB, negated⟩
  obtain ⟨ψ, sigma, closed, verified⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_uniform_original_finite_formula_l quantifier literal
  refine ⟨ψ, sigma, closed, ?_⟩
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀
  intro lim ob ab source target sourceCode acceptable height μY large emb crit derived family
  intro activeCode ne oneX limL heightL passive G a t ξ
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let nativeAtom (x : M.Domain) : Prop :=
    YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d Kp ω κ L X F
      ((slot usePointA).value x a.val) ((slot usePointG).value x t.val) ((slot usePointB).value x ξ.val)
  have readSlot (usePoint : Bool) (x parameter : M.Domain) :
      (slot usePoint).value x parameter =
        (match usePoint with
         | false => parameter
         | true => x) := by
    cases usePoint <;> rfl
  have readQuantifier (D : M.Domain) (P : M.Domain → Prop) :
      quantifier.holds (M := M) D P =
        (match universal with
         | false => ∃ x, M.mem x D ∧ P x
         | true => ∀ x, M.mem x D → P x) := by
    cases universal <;> rfl
  have readLiteral (x : M.Domain) :
      literal.holds Kp ω κ L X F x a.val t.val ξ.val =
        (match negated with
         | false => nativeAtom x
         | true => ¬ nativeAtom x) := by
    cases negated <;> rfl
  have native := verified Z lim ob ab source target sourceCode acceptable height μY large
    emb crit derived family activeCode ne oneX limL heightL passive G a t ξ
  simp only [readQuantifier, readLiteral, nativeAtom, readSlot,
    YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d,
    YesMetaZFC.SetTheory.InnerModel.Momega_extender_fragment_d] at native
  exact native
