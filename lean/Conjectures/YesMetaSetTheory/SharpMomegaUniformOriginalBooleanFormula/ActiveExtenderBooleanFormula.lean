import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula.ActiveExtenderBooleanSyntax
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderAtomTrace

/-! # 原顶扩张子的有限布尔组合的被动正规式

Mitchell–Steel 定义 2.0.3 和引理 2.1 的布尔步骤。实际三列查询由同一函数图
证书编号，某一原顶扩张子片段同时核验所有行的正负符号。语法构造在选择背景
模型和主动层之前固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private def momega_boolean_arg_l {d} (i : Fin d) : Fin (d + 11) :=
  i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

private def momega_boolean_slots_l {m d} (slots : Fin m → MomegaExtenderSlots d)
    (i : Fin m) : MomegaExtenderSlots (d + 11) :=
  ⟨momega_boolean_arg_l (slots i).piece, momega_boolean_arg_l (slots i).test,
    momega_boolean_arg_l (slots i).bound⟩

-- 绑定深度由新至旧为 Pos、B、G、A、U、n、ω、κ、D、b、δ，然后是原参数。
private noncomputable def momega_boolean_guard_m {m d} (slots : Fin m → MomegaExtenderSlots d)
    (p : MomegaExtenderBoolean m d) : Formula 1 (d + 11) :=
  .conj (pr_base_m (momega_numbered_rows_m (momega_boolean_slots_l slots)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)))
    (MomegaExtenderBoolean.compile momega_boolean_arg_l (.bound 5) (.bound 0) p)

private theoremₛ momega_boolean_guard_delta_l {m d} (slots : Fin m → MomegaExtenderSlots d)
    (p : MomegaExtenderBoolean m d) : Pr_delta_d (momega_boolean_guard_m slots p) :=
  .conj (.pure (momega_numbered_rows_delta_l ..)) (p.compile_delta_l ..)

private theoremₛ momega_boolean_guard_closed_l {m d} (slots : Fin m → MomegaExtenderSlots d)
    (p : MomegaExtenderBoolean m d) : (momega_boolean_guard_m slots p).FreeClosed :=
  ⟨pr_base_closed_l _ (momega_numbered_rows_closed_l ..), p.compile_closed_l _ _ _ rfl rfl⟩

private theoremₛ momega_boolean_guard_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tx : M.TransitiveSet X)
    {m d} (slots : Fin m → MomegaExtenderSlots d) (p : MomegaExtenderBoolean m d)
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) (d + 11)) :
    Formula.satisfies ρ (momega_boolean_guard_m slots p) ↔
      MomegaNumberedRows_d
        (fun i => ((ρ.reindex momega_boolean_arg_l).bound (slots i).piece).val)
        (fun i => ((ρ.reindex momega_boolean_arg_l).bound (slots i).test).val)
        (fun i => ((ρ.reindex momega_boolean_arg_l).bound (slots i).bound).val)
        (ρ.bound 5).val (ρ.bound 4).val (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val ∧
      MomegaExtenderBoolean.holds (ρ.reindex momega_boolean_arg_l)
        (fun j => ∃ i, M.mem i (ρ.bound 5).val ∧ Num_d j.val i ∧ M.mem i (ρ.bound 0).val) p := by
  rw [momega_boolean_guard_m, Formula.satisfies_conj_iff,
    pr_base_sat_l (kp_pair_l k) k hs tx ρ _ (momega_numbered_rows_delta_l ..)]
  exact and_congr (momega_numbered_rows_sat_l k.1 ..) (MomegaExtenderBoolean.compile_sat_l k hs tx ..)

private def momega_boolean_query_args_l (d : Nat) (i : Fin 10) : Term (d + 11) :=
  .bound (([6, 7, 8, 9, 10, 5, 0, 3, 2, 1] : List (Fin (d + 11))).get i)

private theoremₛ momega_boolean_query_syntax_l {m d} (slots : Fin m → MomegaExtenderSlots d)
    (p : MomegaExtenderBoolean m d) :
    ∃ ψ : Formula 1 (d + 5), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N (d + 5)), Formula.satisfies ρ ψ ↔
        ∃ n U A G B Pos : N.Domain,
          Formula.satisfies ((((((ρ.push n).push U).push A).push G).push B).push Pos)
            (momega_boolean_guard_m slots p) ∧
          Formula.satisfies
            (⟨fun i => [ρ.bound 0, ρ.bound 1, ρ.bound 2, ρ.bound 3, ρ.bound 4,
              n, Pos, A, G, B].get i, fun _ => ρ.bound 0⟩ : Env N 10) pr_momega_signed_query_m := by
  obtain ⟨body, sigma, closed, read⟩ := pr_s1_guard_l
    (momega_boolean_guard_delta_l slots p) (momega_boolean_guard_closed_l slots p)
    (pr_momega_signed_query_sigma1_l.bind_l (momega_boolean_query_args_l d))
    ((Definitional.Formula.freeClosed_bind_iff_of_closed (momega_boolean_query_args_l d)
      (fun _ => rfl) _).mpr pr_momega_signed_query_closed_l)
  refine ⟨.existsE (.existsE (.existsE (.existsE (.existsE (.existsE body))))),
    .existsE (.existsE (.existsE (.existsE (.existsE (.existsE sigma))))), closed, ?_⟩
  intro N ρ
  simp only [Formula.satisfies_exists_iff]
  refine exists_congr fun n => exists_congr fun U => exists_congr fun A =>
    exists_congr fun G => exists_congr fun B => exists_congr fun Pos => (read _).trans (and_congr_right fun _ => ?_)
  refine (Formula.satisfies_bind_closed_l ⟨pr_momega_signed_query_m, pr_momega_signed_query_closed_l⟩
    _ (.bound 6) (momega_boolean_query_args_l d)).trans ?_
  apply Formula.closed_env_l _ pr_momega_signed_query_closed_l
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))))) i

/-- 相同的有限布尔树和原子坐标表给出统一的被动 Σ₁ 公式。每个主动层中只用一组
    真实的三列查询，以及同一原顶扩张子的一片。 -/
theoremₛ sharp4MOmega_uniform_original_boolean_formula_l {m d} (slots : Fin m → MomegaExtenderSlots d)
    (p : MomegaExtenderBoolean m d) :
    ∃ ψ : Formula 1 (d + 5), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {M : Structure.{u}} (Z : M.Models ZF),
        let Kp := ZF.modelsKP Z
        let I := kp_pair_l Kp
        ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ : M.Domain}
          (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
          (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
          (sourceCode : Ep_source_d I ω κ K X R)
          (acceptable : Ra_acceptable_d Kp E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
          (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo I f μ θ)
          (emb : Spred_emb_d I ω X P Y B j) (crit : Wd_crit_d I X j κ k)
          (derived : Es_family_d I j κ L S₀ F) (family : Em_source_d ω κ L X F)
          (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
          (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (heightL : Ra_height_d L X)
          (passive : Spred_d I c X E R₀)
          (input : Env (smdl_structure_l I (R := R₀) passive.1.2.1) d),
          MomegaExtenderBoolean.holds input
            (fun i => Momega_extender_atom_d Kp ω κ L X F
              (input.bound (slots i).piece).val (input.bound (slots i).test).val
              (input.bound (slots i).bound).val) p ↔
          ∃ D b δ : {x // M.mem x X}, Momega_extender_atom_d Kp ω κ L X F D.val b.val δ.val ∧
            Formula.satisfies (((((input.push δ).push b).push D).push ⟨κ, crit.source⟩).push
              ⟨ω, sourceCode.omega_mem⟩) ψ := by
  obtain ⟨ψ, sigma, closed, read⟩ := momega_boolean_query_syntax_l slots p
  refine ⟨ψ, sigma, closed, ?_⟩
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀
  intro lim ob ab source target sourceCode acceptable height μY large emb crit derived family
  intro active ne oneX limL heightL passive input
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  let N := smdl_structure_l I (R := R₀) passive.1.2.1
  let ρ (D b δ : {x // M.mem x X}) : Env N (d + 5) :=
    ((((input.push δ).push b).push D).push ⟨κ, crit.source⟩).push ⟨ω, sourceCode.omega_mem⟩
  have tx := sourceCode.transitive
  constructor
  · intro original
    obtain_dep ⟨n, U, A₀, G₀, B₀, nX, uX, aX, gX, bX, rows⟩ :=
      momega_numbered_rows_exists_l Z sourceCode.omega lim.1 source sourceCode.omega_mem oneX
        (fun i => input.bound (slots i).piece) (fun i => input.bound (slots i).test)
        (fun i => input.bound (slots i).bound)
    have nw := num_mem_l Kp.1 sourceCode.omega rows.length
    obtain_dep ⟨Pos, posX, _, _, _, D, b, δ, _, exactTrace, whole, checked⟩ :=
      sharp4MOmega_atom_trace_query_l Z lim ob ab source target sourceCode acceptable height μY large
        emb crit derived family active ne oneX limL heightL passive nw
        (rows.pieces.mono_target_l (tx U uX)) (rows.tests.mono_target_l (tx U uX))
        (rows.bounds.mono_target_l (tx U uX))
    have bits := (p.holds_congr_l input (fun i => rows.sign_l Kp.1 exactTrace i)).mp original
    refine ⟨D, b, δ, whole, (read (ρ D b δ)).mpr ?_⟩
    refine ⟨⟨n, nX⟩, ⟨U, uX⟩, ⟨A₀, aX⟩, ⟨G₀, gX⟩, ⟨B₀, bX⟩, ⟨Pos, posX⟩, ?_, checked⟩
    exact (momega_boolean_guard_sat_l Kp passive tx slots p _).mpr ⟨rows, bits⟩
  · rintro ⟨D, b, δ, whole, verified⟩
    obtain ⟨n, U, A₀, G₀, B₀, Pos, guard, checked⟩ := (read (ρ D b δ)).mp verified
    obtain ⟨rows, bits⟩ := (momega_boolean_guard_sat_l Kp passive tx slots p _).mp guard
    have nw := num_mem_l Kp.1 sourceCode.omega rows.length
    have exactTrace := (sharp4MOmega_signed_atoms_query_l Z lim ob ab source target sourceCode
      acceptable height μY large emb crit derived family active ne oneX limL heightL passive nw
      Pos.property (rows.pieces.mono_target_l (tx U.val U.property))
      (rows.tests.mono_target_l (tx U.val U.property))
      (rows.bounds.mono_target_l (tx U.val U.property))).mpr
        ⟨A₀.property, G₀.property, B₀.property, D, b, δ, whole, checked⟩
    exact (p.holds_congr_l input (fun i => rows.sign_l Kp.1 exactTrace i)).mpr bits

end YesMetaZFC.SetTheory.InnerModel
