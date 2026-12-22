import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedMatrix
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderRowSelection
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedFamily
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedQuery
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderAtomTrace

theorem Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace :
  ∃ query : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 10,
  YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d query ∧ query.FreeClosed ∧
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
    ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ n A₀ G₀ B₀ : M.Domain}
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
      (passive : YesMetaZFC.SetTheory.Internal.Spred_d I c X E R₀) (hn : M.mem n ω)
      (queriesA : seq n X A₀) (queriesG : seq n X G₀) (queriesB : seq n X B₀),
      let agrees (Pos : M.Domain) :=
        ∀ i a t ξ, entry i a A₀ → entry i t G₀ → entry i ξ B₀ →
          (atom ω κ L X F a t ξ ↔ M.mem i Pos)
      let verifies (Pos : M.Domain) (posX : M.mem Pos X) :=
        ∃ (aX : M.mem A₀ X) (gX : M.mem G₀ X) (bX : M.mem B₀ X)
          (D b δ : {x // M.mem x X}),
          atom ω κ L X F D.val b.val δ.val ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
            (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ,
              ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩, ⟨Pos, posX⟩,
              ⟨A₀, aX⟩, ⟨G₀, gX⟩, ⟨B₀, bX⟩].get i, fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
              YesMetaZFC.SetTheory.Env
                (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R₀) passive.1.2.1) 10) query
      (∃ (Pos : M.Domain) (posX : M.mem Pos X),
        M.MemberSubset Pos n ∧ agrees Pos ∧ verifies Pos posX ∧
          ∀ Q, M.MemberSubset Q n → agrees Q → Q = Pos) ∧
      (∀ (Pos : M.Domain) (posX : M.mem Pos X), agrees Pos ↔ verifies Pos posX) := by
  refine ⟨YesMetaZFC.SetTheory.InnerModel.pr_momega_signed_query_m,
    YesMetaZFC.SetTheory.InnerModel.pr_momega_signed_query_sigma1_l,
    YesMetaZFC.SetTheory.InnerModel.pr_momega_signed_query_closed_l, ?_⟩
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ n A₀ G₀ B₀
    lim ob ab source target sourceCode acceptable height μY large emb crit derived family
    activeCode ne oneX limL heightL passive hn queriesA queriesG queriesB
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  constructor
  · obtain ⟨Pos, posX, aX, gX, bX, D, b, δ, sub, agreement, positive, verified⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_atom_trace_query_l Z lim ob ab source target
        sourceCode acceptable height μY large emb crit derived family activeCode ne oneX limL heightL
        passive hn queriesA queriesG queriesB
    refine ⟨Pos, posX, sub, agreement, ⟨aX, gX, bX, D, b, δ, positive, verified⟩, ?_⟩
    intro Q qsub qagree
    apply Kp.1.eq_of_same_members Q Pos
    intro i
    have same (hi : M.mem i n) : M.mem i Q ↔ M.mem i Pos := by
      obtain ⟨a, _, ia⟩ := queriesA.2.1 i hi
      obtain ⟨t, _, it⟩ := queriesG.2.1 i hi
      obtain ⟨ξ, _, iξ⟩ := queriesB.2.1 i hi
      exact (qagree i a t ξ ia it iξ).symm.trans (agreement i a t ξ ia it iξ)
    exact ⟨fun h => (same (qsub i h)).mp h, fun h => (same (sub i h)).mpr h⟩
  · intro Pos posX
    exact YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_signed_atoms_query_l Z lim ob ab source target
      sourceCode acceptable height μY large emb crit derived family activeCode ne oneX limL heightL
      passive hn posX queriesA queriesG queriesB
