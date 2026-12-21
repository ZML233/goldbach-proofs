import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderCommonFragment
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderNegativeForm
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderQuery

theorem Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let seq := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let hit (F a T : M.Domain) := ∃ U, entry a U F ∧ M.mem T U
  let active (X E F zero one A : M.Domain) :=
    ∀ p, M.mem p A ↔ M.mem p X ∧
      ((∃ x, M.mem x X ∧ M.mem x E ∧ pair p zero x) ∨
        ∃ a T q U, M.mem a X ∧ M.mem T X ∧ pair p one q ∧
          pair q a T ∧ entry a U F ∧ M.mem T U)
  let fragment (ω ξ C F D : M.Domain) :=
    ∀ p, M.mem p D ↔ ∃ a T, pair p a T ∧
      (∃ n, M.mem n ω ∧ seq n ξ a) ∧ M.mem T C ∧ hit F a T
  let atom (ω κ L X F D g ξ : M.Domain) :=
    M.mem ξ L ∧ M.mem g X ∧
      ∃ C, seq κ C g ∧ M.IsRangeOf I C g ∧ fragment ω ξ C F D
  let localTest (ω κ ξ g U p : M.Domain) :=
    ∃ a, M.mem a U ∧ ∃ T, M.mem T U ∧ pair p a T ∧
      (∃ n, M.mem n ω ∧ seq n ξ a) ∧ ∃ j, M.mem j κ ∧ entry j T g
  let localPiece (ω κ D b δ S g ξ U : M.Domain) :=
    M.mem ξ δ ∧ M.TransitiveSet U ∧ M.MemberSubset D U ∧ seq κ U g ∧
      (∀ j, M.mem j κ → ∃ T, M.mem T U ∧ entry j T g ∧ ∃ k, M.mem k κ ∧ entry k T b) ∧
      (∀ p, M.mem p S → M.mem p D ∧ localTest ω κ ξ g U p) ∧
      (∀ p, M.mem p D → localTest ω κ ξ g U p → M.mem p S)
  let familyCheck (ω κ D b δ n H D₀ B₀ U : M.Domain) :=
    seq n U H ∧ seq n U D₀ ∧ seq n U B₀ ∧
      ∀ i, M.mem i n → ∀ S, M.mem S U → ∀ g, M.mem g U → ∀ ξ, M.mem ξ U →
        (entry i S D₀ ∧ entry i g H ∧ entry i ξ B₀) → localPiece ω κ D b δ S g ξ U
  ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : level E α X) (target : level E β Y)
    (sourceCode : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E β)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo I f μ θ)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y B j)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j κ k)
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I j κ L S₀ F)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (activeCode : active X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (inside : M.MemberSubset L X),
    (∀ (oL : M.IsOrdinal L) {g ξ : M.Domain}, M.mem ξ L → M.mem g X →
      M.IsSetFunction I g → M.IsDomainOf I κ g →
      ∃ D, M.mem D X ∧ atom ω κ L X F D g ξ ∧
        ∀ n a i T, M.mem n ω → seq n ξ a → entry i T g →
          (entry a T D ↔ hit F a T)) ∧
    (∀ (oL : M.IsOrdinal L) {δ : M.Domain}, M.mem δ L → ∀ D' g ξ,
      ¬ atom ω κ L X F D' g ξ ↔
        ∃ D b φ, M.mem D X ∧ M.mem b X ∧ M.mem φ X ∧ atom ω κ L X F D b φ ∧
          ((¬ M.mem ξ L ∨ ¬ M.mem g X ∨ ¬ M.IsSetFunction I g ∨ ¬ M.IsDomainOf I κ g) ∨
            (b = g ∧ φ = ξ ∧ D ≠ D'))) ∧
    (∀ (limL : M.IsLimitOrdinal L) {c R₀ n H D₀ B₀ : M.Domain}
      (passive : YesMetaZFC.SetTheory.Internal.Spred_d I c X E R₀)
      (hn : M.mem n ω) (tests : seq n X H) (pieces : seq n X D₀) (bounds : seq n X B₀),
      (∀ i S g ξ, entry i S D₀ → entry i g H → entry i ξ B₀ → atom ω κ L X F S g ξ) ↔
        ∃ D b δ U, M.mem D X ∧ M.mem b X ∧ M.mem δ X ∧ M.mem U X ∧
          M.mem H X ∧ M.mem D₀ X ∧ M.mem B₀ X ∧ atom ω κ L X F D b δ ∧
          familyCheck ω κ D b δ n H D₀ B₀ U) ∧
    (∀ {g ξ c Q V : M.Domain}
      (oL : M.IsOrdinal L) (ξL : M.mem ξ L)
      (gX : M.mem g X) (gfun : M.IsSetFunction I g) (domain : M.IsDomainOf I κ g)
      (code : YesMetaZFC.SetTheory.Internal.Spred_d I c X A Q) (tv : M.TransitiveSet V)
      (covered : ∀ a T, M.mem a V → M.mem T V → hit F a T →
        (∃ n, M.mem n ω ∧ seq n ξ a) ∧ ∃ i, entry i T g)
      (z o s : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one) (sV : M.mem s.val V),
      ∃ D, M.mem D X ∧ atom ω κ L X F D g ξ ∧
        ∃ yes no : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 4,
          YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d yes ∧ yes.FreeClosed ∧
          YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d no ∧ no.FreeClosed ∧
          ∀ x : {v // M.mem v X}, M.mem x.val V →
            let ρ : YesMetaZFC.SetTheory.Env
                (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := Q) code.1.2.1) 1 :=
              ⟨fun _ => s, fun _ => s⟩
            let η := ((ρ.push z).push o).push x
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η yes ↔
              ∃ a, M.mem a s.val ∧ entry a x.val D) ∧
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η yes ↔
              ∃ a, M.mem a s.val ∧ hit F a x.val) ∧
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η no ↔
              ∀ a, M.mem a s.val → ¬ entry a x.val D) ∧
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η no ↔
              ∀ a, M.mem a s.val → ¬ hit F a x.val)) := by
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A
    lim ob ab source target sourceCode acceptable height μY large emb crit derived family
    activeCode ne oneX inside
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro oL g ξ ξL gX gfun domain
    obtain ⟨D, dX, positive⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_extender_atom_exists_l Z lim ob ab source target
        sourceCode acceptable height μY large emb crit derived family activeCode ne oneX
        (inside ξ ξL) oL ξL gX gfun domain
    refine ⟨D, dX, positive, ?_⟩
    intro n a i T hn ha test
    exact YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d.measure_l Kp positive hn ha test
  · intro oL δ δL D' g ξ
    exact YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_extender_atom_neg_witness_l Z
      (D' := D') (g := g) (ξ := ξ) lim ob ab source target sourceCode acceptable height μY large
      emb crit derived family activeCode ne oneX oL inside δL
  · intro limL c R₀ n H D₀ B₀ passive hn tests pieces bounds
    have same := YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_extender_atoms_common_l Z lim ob ab
      source target sourceCode acceptable height μY large emb crit derived family activeCode ne
      oneX limL inside passive hn tests pieces bounds
    let ωIn : {x // M.mem x X} := ⟨ω, sourceCode.omega_mem⟩
    have reads (hX : M.mem H X) (d0X : M.mem D₀ X) (b0X : M.mem B₀ X)
        (D b δ U : {x // M.mem x X}) :=
      YesMetaZFC.SetTheory.InnerModel.pr_momega_piece_family_sat_l Kp passive sourceCode.transitive
        (⟨fun i => [ωIn, ⟨κ, crit.source⟩, D, b, δ,
          ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩, ⟨H, hX⟩, ⟨D₀, d0X⟩, ⟨B₀, b0X⟩, U].get i,
          fun _ => ωIn⟩ :
          YesMetaZFC.SetTheory.Env
            (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R₀) passive.1.2.1) 10)
        .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    constructor
    · intro allAtoms
      obtain ⟨hX, d0X, b0X, D, b, δ, U, positive, verified⟩ := same.mp allAtoms
      exact ⟨D.val, b.val, δ.val, U.val, D.property, b.property, δ.property, U.property,
        hX, d0X, b0X, positive, (reads hX d0X b0X D b δ U).mp verified⟩
    · rintro ⟨D, b, δ, U, dX, bX, δX, uX, hX, d0X, b0X, positive, verified⟩
      refine same.mpr ⟨hX, d0X, b0X, ⟨D, dX⟩, ⟨b, bX⟩, ⟨δ, δX⟩, ⟨U, uX⟩, positive, ?_⟩
      exact (reads hX d0X b0X ⟨D, dX⟩ ⟨b, bX⟩ ⟨δ, δX⟩ ⟨U, uX⟩).mpr verified
  · intro g ξ c Q V oL ξL gX gfun domain code tv covered z o s hz ho sV
    obtain ⟨D, dX, positive⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_extender_atom_exists_l Z lim ob ab source target
        sourceCode acceptable height μY large emb crit derived family activeCode ne oneX
        (inside ξ ξL) oL ξL gX gfun domain
    let ρ : YesMetaZFC.SetTheory.Env
        (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := Q) code.1.2.1) 1 :=
      ⟨fun _ => s, fun _ => s⟩
    let p : YesMetaZFC.SetTheory.InnerModel.MomegaBounded 2 := .some 1 (.measure 0 1)
    let q : YesMetaZFC.SetTheory.InnerModel.MomegaBounded 2 := .all 1 (.neg (.measure 0 1))
    let yes := YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_m (d := 1) p
    let no := YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_m (d := 1) q
    refine ⟨D, dX, positive, yes, no,
      YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_sigma1_l p,
      YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_closed_l p,
      YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_sigma1_l q,
      YesMetaZFC.SetTheory.InnerModel.pr_momega_restricted_query_closed_l q, ?_⟩
    intro x xV
    have insideV : ∀ i, M.mem ((ρ.push x).bound i).val V :=
      Fin.cases xV (fun _ => sV)
    have cover a T U (aV : M.mem a V) (tV : M.mem T V)
        (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F) (hit : M.mem T U) :=
      covered a T aV tV ⟨U, row, hit⟩
    have yesFragment := YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d.query_l
      Z lim.1 source activeCode ne code tv positive cover ρ z o x hz ho p insideV
    have noFragment := YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d.query_l
      Z lim.1 source activeCode ne code tv positive cover ρ z o x hz ho q insideV
    have yesOriginal := YesMetaZFC.SetTheory.InnerModel.pr_momega_active_query_sat_l
      Z lim.1 source activeCode ne code ρ z o x hz ho p
    have noOriginal := YesMetaZFC.SetTheory.InnerModel.pr_momega_active_query_sat_l
      Z lim.1 source activeCode ne code ρ z o x hz ho q
    exact ⟨yesFragment, yesOriginal, noFragment, noOriginal⟩
