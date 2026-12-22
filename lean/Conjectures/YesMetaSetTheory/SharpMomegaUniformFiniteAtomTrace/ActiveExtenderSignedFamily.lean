import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderCommonFragment
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderNegativeForm
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderRowSelection

/-! # 同一顶扩张子片段上的有限正负查询

把有限索引的三元查询和符号集送到源层。每行用原扩张子的正片段作证，
包括非法负查询的常值测试。共同片段的限制检查与逐行符号检查均使用
被动语言。扩张子长度按 Mitchell–Steel 的索引取源层精确序数高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意内部有限的指定极性三元查询，等价于一个原正片段和两项被动核验。 -/
theoremₛ sharp4MOmega_signed_atoms_common_l
    {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ n A₀ G₀ B₀ Pos : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (heightL : Ra_height_d L X)
    (passive : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X E R₀) (hn : M.mem n ω) (posX : M.mem Pos X)
    (queriesA : Fn0_d n X A₀) (queriesG : Fn0_d n X G₀) (queriesB : Fn0_d n X B₀) :
    let piecesCheck (ω κ D b δ n H D₀ Q U : {x // M.mem x X}) : Prop :=
      Formula.satisfies
        (⟨fun i => [ω, κ, D, b, δ, n, H, D₀, Q, U].get i, fun _ => ω⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 10)
        (pr_momega_piece_family_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9))
    let signedCheck (κ V Pos n A₀ G₀ B₀ D₀ H Q : {x // M.mem x X}) : Prop :=
      Formula.satisfies
        (⟨fun i => [κ, V, Pos, n, A₀, G₀, B₀, D₀, H, Q].get i, fun _ => κ⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 10)
        (pr_momega_signed_family_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9))
    (∀ i a t ξ, Rd_entry_d i a A₀ → Rd_entry_d i t G₀ → Rd_entry_d i ξ B₀ →
      (Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F a t ξ ↔ M.mem i Pos)) ↔
      ∃ (aX : M.mem A₀ X) (gX : M.mem G₀ X) (bX : M.mem B₀ X) (D b δ H D₀ Q U V : {x // M.mem x X}),
        Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D.val b.val δ.val ∧
        piecesCheck ⟨ω, sourceCode.omega_mem⟩ ⟨κ, crit.source⟩ D b δ
          ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩ H D₀ Q U ∧
        signedCheck ⟨κ, crit.source⟩ V ⟨Pos, posX⟩ ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩
          ⟨A₀, aX⟩ ⟨G₀, gX⟩ ⟨B₀, bX⟩ D₀ H Q := by
  intro piecesCheck signedCheck
  have tx := sourceCode.transitive
  let n' : {x // M.mem x X} := ⟨n, tx ω sourceCode.omega_mem n hn⟩
  let κ' : {x // M.mem x X} := ⟨κ, crit.source⟩
  have pieceSat (D b δ H D₀ Q U : {x // M.mem x X}) :
      piecesCheck ⟨ω, sourceCode.omega_mem⟩ κ' D b δ n' H D₀ Q U ↔
      Momega_piece_family_d ω κ D.val b.val δ.val n H.val D₀.val Q.val U.val :=
    pr_momega_piece_family_sat_l (ZF.modelsKP Z) passive tx
      ⟨fun i => [⟨ω, sourceCode.omega_mem⟩, κ', D, b, δ, n', H, D₀, Q, U].get i,
        fun _ => ⟨ω, sourceCode.omega_mem⟩⟩
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have signedSat (V A₀ G₀ B₀ D₀ H Q : {x // M.mem x X}) :
      signedCheck κ' V ⟨Pos, posX⟩ n' A₀ G₀ B₀ D₀ H Q ↔
      Momega_signed_family_d κ V.val Pos n A₀.val G₀.val B₀.val D₀.val H.val Q.val :=
    pr_momega_signed_family_sat_l (ZF.modelsKP Z) passive tx
      ⟨fun i => [κ', V, ⟨Pos, posX⟩, n', A₀, G₀, B₀, D₀, H, Q].get i, fun _ => κ'⟩
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have inside : M.MemberSubset L X := fun ξ ξL => ((heightL ξ).mp ξL).1
  constructor
  · intro read
    have hw := sourceCode.omega
    have cl := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
    have aX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) queriesA)
    have gX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) queriesG)
    have bX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) queriesB)
    obtain_dep ⟨W, wX, tw, gw⟩ := ja_transitive_enclosure_l Z source gX
    have choose i (hi : M.mem i n) :
        ∃ S, M.mem S X ∧ ∃ g, M.mem g X ∧ ∃ η, M.mem η X ∧
          Momega_witness_row_d (ZF.modelsKP Z) ω κ L X F W Pos A₀ G₀ B₀ i S g η := by
      obtain_dep ⟨a, aIn, ia⟩ := queriesA.2.1 i hi
      obtain_dep ⟨t, tIn, it⟩ := queriesG.2.1 i hi
      obtain_dep ⟨ξ, ξIn, iξ⟩ := queriesB.2.1 i hi
      classical
      by_cases sign : M.mem i Pos
      · exact ⟨a, aIn, t, tIn, ξ, ξIn, (read i a t ξ ia it iξ).mpr sign,
          a, aIn, t, tIn, ξ, ξIn, ia, it, iξ, .inl ⟨sign, rfl, rfl, rfl⟩⟩
      · have no : ¬ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F a t ξ := fun h => sign ((read i a t ξ ia it iξ).mp h)
        have κL := (heightL κ).mpr ⟨crit.source, crit.ordinal⟩
        obtain_dep ⟨S, g, η, sX, gIn, ηX, atom, reason⟩ :=
          (sharp4MOmega_extender_atom_neg_witness_l Z lim ob ab source target sourceCode acceptable height μY
            large emb crit derived family active ne oneX limL.1 inside κL).mp no
        rcases reason with bad | different
        · have invalid := (momega_invalid_test_iff_l (ZF.modelsKP Z) heightL tw (rd_entry_transitive_l tw gw it).2 tIn ξIn).mp bad
          exact ⟨S, sX, g, gIn, η, ηX, atom, a, aIn, t, tIn, ξ, ξIn, ia, it, iξ,
            .inr ⟨sign, invalid.elim Or.inl (fun h => .inr (.inl h))⟩⟩
        · exact ⟨S, sX, g, gIn, η, ηX, atom, a, aIn, t, tIn, ξ, ξIn, ia, it, iξ,
            .inr ⟨sign, .inr (.inr different)⟩⟩
    obtain_dep ⟨D₀, H, Q, d0X, hX, qX, d0fn, hfn, qfn, selected⟩ :=
      sharp4MOmega_choose_signed_rows_l Z hw lim.1 source oneX hn choose
    obtain_dep ⟨_, _, _, D, b, δ, U, whole, pieceChecks⟩ :=
      (sharp4MOmega_extender_atoms_common_l Z lim ob ab source target sourceCode acceptable height μY
        large emb crit derived family active ne oneX limL inside passive hn hfn d0fn qfn).mp
        (fun i S g η iS ig iη => (selected i S g η iS ig iη).1)
    obtain_dep ⟨V, vX, tv, _, into⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) cl wX tw [A₀, G₀, B₀, D₀, H, Q] (by
      intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      have tX : M.mem T X := by
        rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
        · exact aX
        · exact gX
        · exact bX
        · exact d0X
        · exact hX
        · exact qX
      exact ja_transitive_enclosure_l Z source tX)
    have af := fn0_function_l (ZF.modelsKP Z) queriesA
    have gf := fn0_function_l (ZF.modelsKP Z) queriesG
    have bf := fn0_function_l (ZF.modelsKP Z) queriesB
    have signed : Momega_signed_family_d κ V Pos n A₀ G₀ B₀ D₀ H Q := by
      refine ⟨tv, into A₀ (by simp), into G₀ (by simp), into B₀ (by simp), into D₀ (by simp),
        into H (by simp), into Q (by simp), ?_⟩
      rintro i _ a _ t _ ξ _ S _ g _ η _ ⟨ia, it, iξ, iS, ig, iη⟩
      obtain_dep ⟨_, a', _, t', _, ξ', _, ia', it', iξ', same⟩ := selected i S g η iS ig iη
      have ea := af.1.2 i a' a ia' ia
      have et := gf.1.2 i t' t it' it
      have eξ := bf.1.2 i ξ' ξ iξ' iξ
      subst a' t' ξ'
      rcases same with yes | ⟨no, notOrd | notFn | different⟩
      · exact .inl yes
      · exact .inr ⟨no, .inl notOrd⟩
      · have tW := (rd_entry_transitive_l tw gw it).2
        exact .inr ⟨no, .inr (.inl (fun f =>
          notFn (f.retarget_l (fun _ _ edge => (rd_entry_transitive_l tw tW edge).2))))⟩
      · exact .inr ⟨no, .inr (.inr different)⟩
    exact ⟨aX, gX, bX, D, b, δ, ⟨H, hX⟩, ⟨D₀, d0X⟩, ⟨Q, qX⟩, U, ⟨V, vX⟩, whole,
      pieceChecks, (signedSat ..).mpr signed⟩
  · rintro ⟨aX, gX, bX, D, b, δ, H, D₀, Q, U, V, whole, pieceChecks, signChecks⟩
    have pieces := (pieceSat ..).mp pieceChecks
    have signed := (signedSat ..).mp signChecks
    intro i a t ξ ia it iξ
    have hi := (queriesA.bound_l ia).1
    obtain_dep ⟨S, _, iS⟩ := pieces.2.1.2.1 i hi
    obtain_dep ⟨g, gU, ig⟩ := pieces.1.2.1 i hi
    obtain_dep ⟨η, _, iη⟩ := pieces.2.2.1.2.1 i hi
    have pieceG := tx U.val U.property g gU
    have good := ((Momega_extender_atom_d.local_piece_iff_l Z lim.1 source limL.1 whole pieceG).mpr
      (pieces.row_l iS ig iη)).1
    have comparison := signed.row_l hi ia it iξ iS ig iη
    have tV := (rd_entry_transitive_l signed.1 signed.2.2.1 it).2
    exact comparison.atom_l (ZF.modelsKP Z) heightL signed.1 tV (queriesG.bound_l it).2 (queriesB.bound_l iξ).2 good

end YesMetaZFC.SetTheory.InnerModel
