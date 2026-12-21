import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderLocalPiece
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderSharedTests
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.SuccessorCutpoint
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 有限主动片段合成一个原片段

Mitchell–Steel 引理 2.1 的有限合并步骤。共同见证仍是原顶扩张子的正片段。
逐项条件只检查被动 Δ₀ 公式，保留三列所给的原片段、原测试图和原序数界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意内部有限族的原三元片段等价于一个原片段及逐项的被动限制检查。 -/
theoremₛ sharp4MOmega_extender_atoms_common_l
    {ω E P B α β μ X Y j κ k K R L S₀ F zero one A n H D₀ B₀ c R₀ : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (inside : M.MemberSubset L X)
    (passive : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X E R₀)
    (hn : M.mem n ω) (tests : Fn0_d n X H) (pieces : Fn0_d n X D₀) (bounds : Fn0_d n X B₀) :
    let check (ω κ D b δ n H D₀ B₀ U : {x // M.mem x X}) : Prop :=
      Formula.satisfies
        (⟨fun i => [ω, κ, D, b, δ, n, H, D₀, B₀, U].get i, fun _ => ω⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 10)
        (pr_momega_piece_family_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9))
    (∀ i S g ξ, Rd_entry_d i S D₀ → Rd_entry_d i g H → Rd_entry_d i ξ B₀ →
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F S g ξ) ↔
      ∃ (hX : M.mem H X) (d0X : M.mem D₀ X) (b0X : M.mem B₀ X)
        (D b δ U : {x // M.mem x X}),
        Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D.val b.val δ.val ∧
        check ⟨ω, sourceCode.omega_mem⟩ ⟨κ, crit.source⟩ D b δ
          ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩ ⟨H, hX⟩ ⟨D₀, d0X⟩ ⟨B₀, b0X⟩ U := by
  intro check
  let KpI := ZF.models_kpi_l Z
  have hw := sourceCode.omega
  have cl := (ja_value_closed_l KpI lim.1 source).1
  have hX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) tests)
  have d0X := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) pieces)
  have b0X := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) bounds)
  have sat (o k D b δ l H D₀ B₀ U : {x // M.mem x X}) :
      check o k D b δ l H D₀ B₀ U ↔ Momega_piece_family_d o.val k.val D.val b.val δ.val l.val
        H.val D₀.val B₀.val U.val :=
    pr_momega_piece_family_sat_l (ZF.modelsKP Z) passive sourceCode.transitive
      ⟨fun i => [o, k, D, b, δ, l, H, D₀, B₀, U].get i, fun _ => o⟩
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  constructor
  · intro atoms
    have limκ := je_critical_limit_l Z hw sourceCode.transitive (ja_value_trans_l KpI target) emb crit
    have rows i g (ig : Rd_entry_d i g H) : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g := by
      have hi := (tests.bound_l ig).1
      obtain_dep ⟨S, _, iS⟩ := pieces.2.1 i hi
      obtain_dep ⟨ξ, _, iξ⟩ := bounds.2.1 i hi
      obtain_dep ⟨_, _, C, fn, _, _⟩ := atoms i S g ξ iS ig iξ
      have map := fn0_function_l (ZF.modelsKP Z) fn
      exact ⟨map.1, map.2.1⟩
    obtain_dep ⟨b, C, bX, _, bmap, range, covers⟩ :=
      momega_shared_tests_l Z hw lim.1 source limκ crit.source sourceCode.below hn oneX tests rows
    obtain_dep ⟨T, _, ran⟩ := cl.exists_l (ZF.modelsKP Z) .range b0X b0X b0X
    have bf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) B₀ n T :=
      fn0_function_l (ZF.modelsKP Z) (bounds.retarget_l (fun i ξ iξ => (ran ξ).mpr ⟨i, iξ⟩))
    have finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω T :=
      ZF.finite_image_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨n, hn, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩ bf
        (fun ξ ht => ((ran ξ).mp ht).imp fun i iξ => ⟨(bounds.bound_l iξ).1, iξ⟩)
    have subL : M.MemberSubset T L := by
      intro ξ ht
      obtain_dep ⟨i, iξ⟩ := (ran ξ).mp ht
      have hi := (bounds.bound_l iξ).1
      obtain_dep ⟨S, _, iS⟩ := pieces.2.1 i hi
      obtain_dep ⟨g, _, ig⟩ := tests.2.1 i hi
      exact (atoms i S g ξ iS ig iξ).1
    have union : M.IsUnionOf L L :=
      fun x => ⟨limL.2.2 x, fun ⟨a, aL, xa⟩ => limL.1.transitive a aL x xa⟩
    obtain_dep ⟨δ, δL, bound⟩ := ZF.finite_union_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw limL.1 union limL.2.1 finite subL
    have δX := inside δ δL
    obtain_dep ⟨D, dX, whole⟩ := sharp4MOmega_extender_atom_exists_l Z lim ob ab source target
      sourceCode acceptable height μY large emb crit derived family active ne oneX δX limL.1 δL
      bX bmap.1 bmap.2.1
    obtain_dep ⟨V, vX, tv, dV⟩ := ja_transitive_enclosure_l Z source dX
    obtain_dep ⟨U, uX, tu, into, graph⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) cl vX tv [H, D₀, B₀] (by
      intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ja_transitive_enclosure_l Z source hX
      · exact ja_transitive_enclosure_l Z source d0X
      · exact ja_transitive_enclosure_l Z source b0X)
    have hU := graph H (by simp)
    have d0U := graph D₀ (by simp)
    have b0U := graph B₀ (by simp)
    have sub := tu D (into D dV)
    refine ⟨hX, d0X, b0X, ⟨D, dX⟩, ⟨b, bX⟩, ⟨δ, δX⟩, ⟨U, uX⟩, whole, (sat ..).mpr ?_⟩
    refine ⟨tests.retarget_l (fun _ _ edge => (rd_entry_transitive_l tu hU edge).2),
      pieces.retarget_l (fun _ _ edge => (rd_entry_transitive_l tu d0U edge).2),
      bounds.retarget_l (fun _ _ edge => (rd_entry_transitive_l tu b0U edge).2), ?_⟩
    intro i _ S _ g _ ξ _ edges
    obtain ⟨iS, ig, iξ⟩ := edges
    refine (Momega_extender_atom_d.local_piece_iff_l Z lim.1 source limL.1 whole (tests.bound_l ig).2).mp
      ⟨atoms i S g ξ iS ig iξ, bound ξ ((ran ξ).mpr ⟨i, iξ⟩), tu, sub, ?_, ?_⟩
    · intro j T jt
      have gU := (rd_entry_transitive_l tu hU ig).2
      exact (rd_entry_transitive_l tu gU jt).2
    · intro j T jt
      obtain_dep ⟨index, edge⟩ := (range T).mp (covers i g j T ig jt)
      exact ⟨index, bmap.input_mem_of_pairMember edge, edge⟩
  · rintro ⟨_, _, _, D, b, δ, U, whole, read⟩
    intro i S g ξ iS ig iξ
    have checks := (sat ..).mp read
    have piece := (Momega_extender_atom_d.local_piece_iff_l Z lim.1 source limL.1 whole
      (tests.bound_l ig).2).mpr (checks.row_l iS ig iξ)
    exact piece.1

end YesMetaZFC.SetTheory.InnerModel
