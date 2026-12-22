import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedFamily
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 有限三元查询的被动 Σ₁ 矩阵

在原共同片段之外绑定两只容器和三张见证图。语法构造独立于背景模型，
实参环境中的三张原查询图和符号集逐行核验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theoremₛ momega_piece_family_bounded_l {d} (ω κ D b δ n H D₀ Q U : Term d) :
    (momega_piece_family_m ω κ D b δ n H D₀ Q U).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
        (momega_local_piece_delta_l ..))))))))

/-- 槽序为 ω、κ、共同片段、测试函数、界、长度、正索引集及原查询三列。 -/
noncomputable def pr_momega_signed_query_m : Formula 1 10 :=
  .existsE (.existsE (.existsE (.existsE (.existsE
    (.conj
      (pr_momega_piece_family_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
        (.bound 10) (.bound 2) (.bound 3) (.bound 1) (.bound 4))
      (pr_momega_signed_family_m (.bound 6) .newest (.bound 11) (.bound 10) (.bound 12)
        (.bound 13) (.bound 14) (.bound 3) (.bound 2) (.bound 1)))))))

theoremₛ pr_momega_signed_query_sigma1_l : Pr_sigma1_d pr_momega_signed_query_m :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.bounded
    (.conj (.pure (momega_piece_family_bounded_l ..)) (.pure (momega_signed_family_delta_l ..))))))))

theoremₛ pr_momega_signed_query_closed_l : pr_momega_signed_query_m.FreeClosed := by
  change (pr_momega_piece_family_m (.bound 5 : Term 15) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    (.bound 10) (.bound 2) (.bound 3) (.bound 1) (.bound 4)).FreeClosed ∧
    (pr_momega_signed_family_m (.bound 6 : Term 15) .newest (.bound 11) (.bound 10) (.bound 12)
      (.bound 13) (.bound 14) (.bound 3) (.bound 2) (.bound 1)).FreeClosed
  exact ⟨pr_base_closed_l _ (momega_piece_family_m_freeClosed _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),
    pr_base_closed_l _ (momega_signed_family_m_freeClosed _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)⟩

private theoremₛ pr_momega_signed_query_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tx : M.TransitiveSet X)
    (ω κ D b δ n Pos A₀ G₀ B₀ : {x // M.mem x X}) :
    Formula.satisfies
      (⟨fun i => [ω, κ, D, b, δ, n, Pos, A₀, G₀, B₀].get i, fun _ => ω⟩ :
        Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 10) pr_momega_signed_query_m ↔
    ∃ U D₀ H Q V : {x // M.mem x X},
      Momega_piece_family_d ω.val κ.val D.val b.val δ.val n.val H.val D₀.val Q.val U.val ∧
      Momega_signed_family_d κ.val V.val Pos.val n.val A₀.val G₀.val B₀.val D₀.val H.val Q.val := by
  let ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 10 :=
    ⟨fun i => [ω, κ, D, b, δ, n, Pos, A₀, G₀, B₀].get i, fun _ => ω⟩
  have rows (U D₀ H Q V : {x // M.mem x X}) :
      let σ := ((((ρ.push U).push D₀).push H).push Q).push V
      (Formula.satisfies σ
        (pr_momega_piece_family_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
          (.bound 10) (.bound 2) (.bound 3) (.bound 1) (.bound 4)) ∧
        Formula.satisfies σ
          (pr_momega_signed_family_m (.bound 6) .newest (.bound 11) (.bound 10) (.bound 12)
            (.bound 13) (.bound 14) (.bound 3) (.bound 2) (.bound 1))) ↔
      Momega_piece_family_d ω.val κ.val D.val b.val δ.val n.val H.val D₀.val Q.val U.val ∧
      Momega_signed_family_d κ.val V.val Pos.val n.val A₀.val G₀.val B₀.val D₀.val H.val Q.val := by
    intro σ
    exact and_congr
      (pr_momega_piece_family_sat_l k hs tx σ (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
        (.bound 10) (.bound 2) (.bound 3) (.bound 1) (.bound 4))
      (pr_momega_signed_family_sat_l k hs tx σ (.bound 6) .newest (.bound 11) (.bound 10) (.bound 12)
        (.bound 13) (.bound 14) (.bound 3) (.bound 2) (.bound 1))
  change Formula.satisfies ρ pr_momega_signed_query_m ↔ _
  simp only [pr_momega_signed_query_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff]
  exact exists_congr fun U => exists_congr fun D₀ => exists_congr fun H =>
    exists_congr fun Q => exists_congr fun V => rows U D₀ H Q V

variable (Z : M.Models ZF)

/-- 三元原子的有限带符号查询收束为同一正片段和一个被动 Σ₁ 公式。 -/
theoremₛ sharp4MOmega_signed_atoms_query_l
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
    (∀ i a t ξ, Rd_entry_d i a A₀ → Rd_entry_d i t G₀ → Rd_entry_d i ξ B₀ →
      (Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F a t ξ ↔ M.mem i Pos)) ↔
      ∃ (aX : M.mem A₀ X) (gX : M.mem G₀ X) (bX : M.mem B₀ X) (D b δ : {x // M.mem x X}),
        Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D.val b.val δ.val ∧
        Formula.satisfies
          (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ,
            ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩, ⟨Pos, posX⟩,
            ⟨A₀, aX⟩, ⟨G₀, gX⟩, ⟨B₀, bX⟩].get i, fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
            Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 10) pr_momega_signed_query_m := by
  have tx := sourceCode.transitive
  refine (sharp4MOmega_signed_atoms_common_l Z lim ob ab source target sourceCode acceptable height μY
    large emb crit derived family active ne oneX limL heightL passive hn posX queriesA queriesG queriesB).trans ?_
  dsimp only
  constructor
  · rintro ⟨aX, gX, bX, D, b, δ, H, D₀, Q, U, V, atom, pieces, signs⟩
    refine ⟨aX, gX, bX, D, b, δ, atom, (pr_momega_signed_query_sat_l (ZF.modelsKP Z) passive tx ..).mpr ?_⟩
    exact ⟨U, D₀, H, Q, V, (pr_momega_piece_family_sat_l (ZF.modelsKP Z) passive tx ..).mp pieces,
      (pr_momega_signed_family_sat_l (ZF.modelsKP Z) passive tx ..).mp signs⟩
  · rintro ⟨aX, gX, bX, D, b, δ, atom, read⟩
    obtain_dep ⟨U, D₀, H, Q, V, pieces, signs⟩ := (pr_momega_signed_query_sat_l (ZF.modelsKP Z) passive tx ..).mp read
    exact ⟨aX, gX, bX, D, b, δ, H, D₀, Q, U, V, atom,
      (pr_momega_piece_family_sat_l (ZF.modelsKP Z) passive tx ..).mpr pieces,
      (pr_momega_signed_family_sat_l (ZF.modelsKP Z) passive tx ..).mpr signs⟩

end YesMetaZFC.SetTheory.InnerModel
